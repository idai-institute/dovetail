import DovetailAuctions.Verify.Manifest
import Lean.Data.Json

/-! # `verify-artifacts` command line (not proved)

Reads a JSON manifest and the output of `sha256sum`, and compares them with the
proved `check` from `DovetailAuctions.Verify.Manifest`. Reading the files and
parsing JSON and `sha256sum` lines are not proved; the comparison is.

```
verify-artifacts files MANIFEST FIELD SUMS   compare a file list with sha256sum output
verify-artifacts value MANIFEST FIELD VALUE  compare one string field with a value
```

`FIELD` is a key of the manifest, or a dotted path such as `artifacts.c_files`.
For `files`, the field is either an object mapping paths to digests or a list of
`{"path": ..., "sha256": ...}` objects. `SUMS` is a file written by `sha256sum`
(`-` reads standard input), run so that its paths equal the manifest paths; a
leading `./` is removed.

Exit status: 0 accepted; 1 rejected (every problem is listed); 2 usage or input
error. -/

namespace DovetailAuctions.Verify
open Lean (Json)

def usage : String := "\
usage:
  verify-artifacts files MANIFEST FIELD SUMS    compare a file list with sha256sum output
  verify-artifacts value MANIFEST FIELD VALUE   compare one string field with a value
FIELD is a manifest key or a dotted path. SUMS is sha256sum output ('-' for standard input).
Exit status: 0 accepted, 1 rejected, 2 usage or input error."

/-- Follows a dotted path in a JSON object. -/
def field (j : Json) (path : String) : Except String Json :=
  (path.splitOn ".").foldlM (init := j) fun j key =>
    match j.getObjVal? key with
    | .ok v => .ok v
    | .error _ => .error s!"the manifest has no field '{path}' (missing '{key}')"

def entriesOfJson (j : Json) : Except String (List Entry) :=
  match j with
  | .obj kvs => kvs.toList.mapM fun (path, d) =>
    match d with
    | .str digest => .ok { path, digest }
    | _ => .error s!"the digest of '{path}' is not a string"
  | .arr items => items.toList.mapM fun item => do
    let path ← item.getObjValAs? String "path"
    let digest ← item.getObjValAs? String "sha256"
    return { path, digest }
  | _ => .error "the field is neither an object of digests nor a list of {path, sha256} entries"

/-- Parses one line of `sha256sum` output: digest, space, space or `*`, path. -/
def parseSumLine (n : Nat) (line : String) : Except String Entry := do
  let cs := line.toList
  if cs.head? == some '\\' then
    throw s!"line {n}: escaped file names (with backslashes or newlines) are not supported"
  let digest := String.ofList (cs.take 64)
  match cs.drop 64 with
  | ' ' :: mode :: rest =>
    unless mode == ' ' || mode == '*' do throw s!"line {n}: not in sha256sum format"
    let rest := if rest.take 2 == ['.', '/'] then rest.drop 2 else rest
    if rest.isEmpty then throw s!"line {n}: empty file name"
    return { path := String.ofList rest, digest }
  | _ => throw s!"line {n}: not in sha256sum format"

def parseSums (text : String) : Except String (List Entry) :=
  ((text.splitOn "\n").zipIdx.filter (fun (l, _) => !l.isEmpty)).mapM fun (l, i) => parseSumLine (i + 1) l

def sideName : Side → String
  | .expected => "manifest"
  | .actual => "sha256sum output"

def Problem.describe : Problem → String
  | .invalidDigest side path digest => s!"invalid digest in the {sideName side} for {path}: '{digest}'"
  | .duplicate side path => s!"listed more than once in the {sideName side}: {path}"
  | .missing path => s!"missing: {path}"
  | .extra path => s!"not in the manifest: {path}"
  | .differs path expected actual => s!"different: {path}\n    expected {expected}\n    found    {actual}"

def readText (path : String) : IO String :=
  if path == "-" then do
    let stdin ← IO.getStdin
    let mut acc := ""
    repeat
      let line ← stdin.getLine
      if line.isEmpty then break
      acc := acc ++ line
    return acc
  else IO.FS.readFile path

def loadManifest (path : String) : IO (Except String Json) := do
  try
    return Json.parse (← IO.FS.readFile path) |>.mapError (s!"{path}: invalid JSON: " ++ ·)
  catch e => return .error s!"{path}: {e}"

def inputError (msg : String) : IO UInt32 := do
  IO.eprintln s!"verify-artifacts: error: {msg}"
  return 2

def cmdFiles (manifestPath fieldPath sumsPath : String) : IO UInt32 := do
  let manifest ← match ← loadManifest manifestPath with
    | .ok j => pure j
    | .error e => return ← inputError e
  let expected ← match field manifest fieldPath >>= entriesOfJson with
    | .ok es => pure es
    | .error e => return ← inputError s!"{manifestPath}: {e}"
  let text ← try readText sumsPath catch e => return ← inputError s!"{sumsPath}: {e}"
  let actual ← match parseSums text with
    | .ok es => pure es
    | .error e => return ← inputError s!"{sumsPath}: {e}"
  let problems := check expected actual
  if problems.isEmpty then
    IO.println s!"verify-artifacts: {fieldPath}: accepted: {expected.length} files, all present, none extra, all digests equal"
    return 0
  IO.println s!"verify-artifacts: {fieldPath}: REJECTED: {problems.length} problems ({expected.length} expected files, {actual.length} found)"
  for p in problems do IO.println s!"  {p.describe}"
  return 1

def cmdValue (manifestPath fieldPath value : String) : IO UInt32 := do
  let manifest ← match ← loadManifest manifestPath with
    | .ok j => pure j
    | .error e => return ← inputError e
  match field manifest fieldPath with
  | .error e => inputError s!"{manifestPath}: {e}"
  | .ok (.str expected) =>
    if expected == value then
      IO.println s!"verify-artifacts: {fieldPath}: accepted: {value}"
      return 0
    IO.println s!"verify-artifacts: {fieldPath}: REJECTED\n  expected {expected}\n  found    {value}"
    return 1
  | .ok _ => inputError s!"{manifestPath}: field '{fieldPath}' is not a string"

def cliMain (args : List String) : IO UInt32 := do
  match args with
  | ["files", m, f, s] => cmdFiles m f s
  | ["value", m, f, v] => cmdValue m f v
  | ["--help"] | ["-h"] => IO.println usage; return 0
  | _ => IO.eprintln usage; return 2

end DovetailAuctions.Verify
