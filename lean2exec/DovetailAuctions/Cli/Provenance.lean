import Lean.Data.Json
import DovetailAuctions.Release

/-! # `provenance` (not proved)

Prints the release name, the Lean toolchain and the SHA-256 of the running
executable. The hash is computed by the system's `sha256sum`, called by absolute
path on the file reported by `IO.appPath` (the running executable).

This is a convenience, not a security check: a modified binary can print anything.
The trustworthy check is `sha256sum` run by the user against a hash they trust: the
one in a release's signed manifest, or one from their own reproducible build. -/

namespace DovetailAuctions.Cli
open Lean (Json toJson)

/-- SHA-256 of the running executable, if a system `sha256sum` is available. -/
def selfHash : IO (Option String × String) := do
  let path ← IO.appPath
  for tool in ["/usr/bin/sha256sum", "/bin/sha256sum"] do
    if ← System.FilePath.pathExists tool then
      let out ← IO.Process.output { cmd := tool, args := #[path.toString] }
      if out.exitCode == 0 then
        return ((out.stdout.splitOn " ").head?, path.toString)
  return (none, path.toString)

def provenanceNote : String :=
  "This self-check is a convenience, not a security check: a modified program can print any hash. " ++
  "To verify, run `sha256sum` on the file yourself and compare with a hash you trust: the one in the " ++
  "signed release manifest of a release, or one from your own build of the same commit (the build is reproducible)."

def cmdProvenance (json : Bool) : IO UInt32 := do
  let (hash, path) ← selfHash
  let released := Release.name != "unreleased"
  let compare := if released then
      s!"the hash in the signed release manifest at {Release.repository}/releases/tag/{Release.name}"
    else "none: this is not a release build, so there is no published hash"
  if json then
    IO.println (Json.mkObj [
      ("program", .str "dovetail-auctions"), ("version", .str Release.version),
      ("release", .str Release.name), ("lean_version", .str Lean.versionString),
      ("lean_githash", .str Lean.githash), ("target", .str System.Platform.target),
      ("executable", .str path),
      ("sha256", match hash with | some h => .str h | none => .null),
      ("compare_with", .str compare), ("note", .str provenanceNote)]).pretty
  else
    IO.println s!"dovetail-auctions {Release.version}"
    IO.println s!"Release:     {Release.name}"
    IO.println s!"Lean:        {Lean.versionString} (toolchain commit {Lean.githash})"
    IO.println s!"Target:      {System.Platform.target}"
    IO.println s!"Executable:  {path}"
    IO.println s!"SHA-256:     {hash.getD "unavailable (no sha256sum found)"}"
    IO.println s!"Published:   {compare}"
    IO.println ""
    IO.println provenanceNote
  return 0

end DovetailAuctions.Cli
