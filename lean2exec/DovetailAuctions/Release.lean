/-! # Release identity

`name` is set by the maintainer release workflow (planned: `docs/RELEASING.md`,
plan section 7) in the commit that is signed and published; it is `unreleased`
otherwise. A Lean file, rather than a text file, is used so that Lake rebuilds the
binary when it changes.
The Dovetail commit is deliberately not recorded here: a commit cannot contain its
own hash. The signed release manifest maps the release name to the commit. -/

namespace DovetailAuctions.Release

def version : String := "0.1.0"

def name : String := "unreleased"

def repository : String := "https://github.com/idai-institute/dovetail"

end DovetailAuctions.Release
