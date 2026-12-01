import Lean

/-! Structural binding of claim types and their semantic dependency closure.
This tool emits data for comparison with a reviewed manifest. It does not
establish proof validity; independent kernel replay and axiom checks do that. -/

namespace DovetailEthereum.ClaimBindings

open Lean

private def tag (name : String) (fields : Array Json := #[]) : Json :=
  .arr (#[.str name] ++ fields)

private def nameData : Name → Json
  | .anonymous => tag "anonymous"
  | .str parent name => tag "str" #[nameData parent, toJson name]
  | .num parent number => tag "num" #[nameData parent, toJson number]

private def levelData : Level → Except String Json
  | .zero => pure (tag "zero")
  | .succ level => return tag "succ" #[← levelData level]
  | .max left right => return tag "max" #[← levelData left, ← levelData right]
  | .imax left right => return tag "imax" #[← levelData left, ← levelData right]
  | .param name => pure (tag "param" #[nameData name])
  | .mvar _ => .error "claim contains a universe metavariable"

private def binderData : BinderInfo → Json
  | .default => .str "default"
  | .implicit => .str "implicit"
  | .strictImplicit => .str "strictImplicit"
  | .instImplicit => .str "instImplicit"

private def expressionData : Expr → Except String Json
  | .bvar index => pure (tag "bvar" #[toJson index])
  | .fvar _ => .error "claim contains a free variable"
  | .mvar _ => .error "claim contains a metavariable"
  | .sort level => return tag "sort" #[← levelData level]
  | .const name levels => return tag "const" #[nameData name, .arr (← levels.toArray.mapM levelData)]
  | .app fn argument => return tag "app" #[← expressionData fn, ← expressionData argument]
  | .lam name type body binder =>
      return tag "lam" #[nameData name, ← expressionData type, ← expressionData body, binderData binder]
  | .forallE name type body binder =>
      return tag "forall" #[nameData name, ← expressionData type, ← expressionData body, binderData binder]
  | .letE name type value body nondependent =>
      return tag "let" #[nameData name, ← expressionData type, ← expressionData value,
        ← expressionData body, toJson nondependent]
  | .lit (.natVal value) => pure (tag "nat" #[toJson value])
  | .lit (.strVal value) => pure (tag "string" #[toJson value])
  | .mdata _ expression => expressionData expression
  | .proj name index value =>
      return tag "proj" #[nameData name, toJson index, ← expressionData value]

private def namesData (names : List Name) : Json := .arr (names.toArray.map nameData)

private def descriptor (info : ConstantInfo) : Except String Json := do
  if info.isUnsafe || info.isPartial then
    throw "claim depends on an unsafe or partial declaration"
  let common := #[nameData info.name, namesData info.levelParams, ← expressionData info.type]
  let shape ← match info with
    | .axiomInfo _ => pure (tag "axiom")
    | .defnInfo value => return tag "definition" #[← expressionData value.value]
    | .thmInfo _ => pure (tag "theorem")
    | .opaqueInfo value => return tag "opaque" #[← expressionData value.value]
    | .inductInfo value => pure (tag "inductive" #[toJson value.numParams,
        toJson value.numIndices, namesData value.all, namesData value.ctors,
        toJson value.numNested, toJson value.isRec, toJson value.isReflexive])
    | .ctorInfo value => pure (tag "constructor" #[nameData value.induct,
        toJson value.cidx, toJson value.numParams, toJson value.numFields])
    | .recInfo value => do
        let rules ← value.rules.toArray.mapM fun rule => do
          pure (tag "rule" #[nameData rule.ctor, toJson rule.nfields, ← expressionData rule.rhs])
        pure (tag "recursor" #[namesData value.all, toJson value.numParams,
          toJson value.numIndices, toJson value.numMotives, toJson value.numMinors,
          .arr rules, toJson value.k])
    | .quotInfo _ => throw "unexpected quotient declaration in the semantic scope"
  pure (.arr (common.push shape))

private def dependencies (info : ConstantInfo) : Array Name := Id.run do
  let mut refs := info.type.getUsedConstants
  match info with
  | .defnInfo value => refs := refs ++ value.value.getUsedConstants
  | .opaqueInfo value => refs := refs ++ value.value.getUsedConstants
  | .inductInfo value => refs := refs ++ value.all.toArray ++ value.ctors.toArray
  | .ctorInfo value => refs := refs.push value.induct
  | .recInfo value =>
      refs := refs ++ value.all.toArray
      for rule in value.rules do
        refs := (refs.push rule.ctor) ++ rule.rhs.getUsedConstants
  | _ => pure ()
  return refs

/-- Serialize the exact theorem types and every reachable in-scope definition,
constructor and recursor. Theorem proof bodies are separately kernel checked.
Ownership follows compiled modules, including extensions outside their namespaces. -/
def inventory (environment : Environment) (scope claims : Array Name) : Except String Json := do
  if claims.isEmpty then throw "claim list must be nonempty"
  let environment := environment.setExporting false
  for name in claims do
    match environment.find? name with
    | some (.thmInfo _) => pure ()
    | _ => throw s!"expected theorem is absent or not a theorem: {name}"
  let mut seen : Std.HashSet Name := {}
  let mut pending := claims
  let mut declarations : Array Json := #[]
  let mut foundations : Array Json := #[]
  while !pending.isEmpty do
    let name := pending.back!
    pending := pending.pop
    unless seen.contains name do
      seen := seen.insert name
      let some info := environment.find? name | throw s!"missing semantic dependency: {name}"
      let some index := environment.getModuleIdxFor? name | throw s!"missing module owner: {name}"
      let owner := environment.header.moduleNames[index]!
      if scope.any (·.isPrefixOf owner) then
        declarations := declarations.push (Json.mkObj [
          ("name", .str name.toString), ("module", .str owner.toString),
          ("descriptor", ← descriptor info)])
        pending := pending ++ dependencies info
      else
        foundations := foundations.push (Json.mkObj [
          ("name", .str name.toString), ("module", .str owner.toString),
          ("identity", nameData name)])
  return Json.mkObj [("schema_version", .str "dovetail-ethereum-claim-structure-v1"),
    ("claims", toJson (claims.map Name.toString)), ("declarations", .arr declarations),
    ("foundations", .arr foundations)]

end DovetailEthereum.ClaimBindings
