import Dovetail.Protocol.Assumptions
import Lean

/-! Trusted, structural export of verification metadata for the CLI.

The exporter normalizes kernel expressions and reads only the expected data
constructors.  It deliberately does not pass values through Lean's extensible
pretty printer: imported protocol modules may register notation and
delaborators, so display text is not a trustworthy policy input. -/
namespace Dovetail.Verification.Metadata

open Lean Meta

private def decodeString (value : Expr) : MetaM String := do
  let value ← withTransparency .all <| whnf value
  match value with
  | .lit (.strVal text) => pure text
  | _ => throwError "verification metadata did not reduce to a string literal"

private def decodeList {α : Type} (decode : Expr → MetaM α) : Nat → Expr → MetaM (List α)
  | 0, _ => throwError "verification metadata exceeded the structural decoding limit"
  | fuel + 1, value => do
      let value ← withTransparency .all <| whnf value
      if value.getAppFn.isConstOf ``List.nil then
        pure []
      else if value.getAppFn.isConstOf ``List.cons then
        let args := value.getAppArgs
        unless args.size == 3 do
          throwError "malformed list constructor in verification metadata"
        let head ← decode args[1]!
        let tail ← decodeList decode fuel args[2]!
        pure (head :: tail)
      else if value.getAppFn.isConstOf ``List.append then
        let args := value.getAppArgs
        unless args.size == 3 do
          throwError "malformed list append in verification metadata"
        let left ← decodeList decode fuel args[1]!
        let right ← decodeList decode fuel args[2]!
        pure (left ++ right)
      else if value.getAppFn.isConstOf ``List.foldr then
        let args := value.getAppArgs
        unless args.size == 5 do
          throwError "malformed list fold in verification metadata"
        let items ← decodeList (fun item => pure item) fuel args[4]!
        let folded := items.foldr (fun item rest => mkApp2 args[2]! item rest) args[3]!
        decodeList decode fuel folded
      else
        throwError "verification metadata did not reduce to a list constructor (head: {value.getAppFn.constName?})"

private def project (projection : Name) (value : Expr) : MetaM Expr :=
  mkAppM projection #[value]

private def namedPair (nameProjection descriptionProjection : Name)
    (value : Expr) : MetaM (String × String) := do
  let name ← decodeString (← project nameProjection value)
  let description ← decodeString (← project descriptionProjection value)
  pure (name, description)

private def premisePair (value : Expr) : MetaM (String × String) :=
  namedPair ``Premise.name ``Premise.description value

private def establishedPair (value : Expr) : MetaM (String × String) :=
  namedPair ``Established.name ``Established.description value

private def argumentTriple (value : Expr) : MetaM (String × String × List String) := do
  let (name, description) ← namedPair ``Argument.name ``Argument.description value
  let dependencies ← decodeList decodeString 32768 (← project ``Argument.dependencies value)
  pure (name, description, dependencies)

private def packageTriple (value : Expr) : MetaM (String × String × List String) := do
  let (name, description) ←
    namedPair ``AssumptionPackage.name ``AssumptionPackage.description value
  let members ← decodeList decodeString 32768 (← project ``AssumptionPackage.members value)
  pure (name, description, members)

private def stringsJson (items : List String) : Json :=
  .arr (items.map Json.str).toArray

private def pairsJson (items : List (String × String)) : Json :=
  .arr (items.map fun (name, description) =>
    .arr #[.str name, .str description]).toArray

private def triplesJson (items : List (String × String × List String)) : Json :=
  .arr (items.map fun (name, description, dependencies) =>
    .arr #[.str name, .str description, stringsJson dependencies]).toArray

private def constant (name : Name) : MetaM Expr :=
  mkConstWithFreshMVarLevels name

/-- Decode requirement names without invoking delaborators. -/
def requirementsJson (bundleName : Name) : MetaM Json := do
  let bundle ← constant bundleName
  let requirements ← project ``Bundle.requirements bundle
  let names ← decodeList (fun requirement => do
    decodeString (← project ``Requirement.name requirement)) 32768 requirements
  pure (stringsJson names)

/-- Decode the proof-connected assurance report as JSON. -/
def assuranceJson (assuranceName : Name) : MetaM Json := do
  let assurance ← constant assuranceName
  let premises ← decodeList premisePair 32768 (← project ``Assurance.premises assurance)
  let established ←
    decodeList establishedPair 32768 (← project ``Assurance.established assurance)
  let arguments ← decodeList argumentTriple 32768 (← project ``Assurance.arguments assurance)
  let dependencies ←
    decodeList decodeString 32768 (← project ``Assurance.certificateDependencies assurance)
  pure <| Json.arr #[pairsJson premises, pairsJson established,
    triplesJson arguments, stringsJson dependencies]

/-- Decode assumption-package membership as JSON. -/
def packagesJson (auditName : Name) : MetaM Json := do
  let audit ← constant auditName
  let packages ← decodeList packageTriple 32768 (← project ``AssumptionAudit.packages audit)
  pure (triplesJson packages)

end Dovetail.Verification.Metadata
