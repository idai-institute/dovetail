#!/usr/bin/env python3
"""Validate library metadata and generate its catalog and Lean reference checks.

This command never invokes Lean. `scripts/validate.py` separately elaborates the
generated checks after the production build and axiom audit. Imported receipts
are unverified historical records, not current verification.
"""
import argparse
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
KINDS = {'property': 'properties', 'proof': 'proofs', 'primitive': 'primitives', 'template': 'templates'}
NAME = re.compile(r'Dovetail(?:\.[A-Za-z_][A-Za-z_0-9]*)*\Z')
ID = re.compile(r'[a-z0-9]+(?:-[a-z0-9]+)*\Z')
ALLOWED_AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}


def load_entries(root=ROOT):
    entries = []
    seen = set()
    imports = set((root / 'Dovetail.lean').read_text().splitlines())
    for path in sorted((root / 'library/entries').rglob('*.json')):
        entry = json.loads(path.read_text())
        if not isinstance(entry, dict):
            raise ValueError(f'{path}: entry must be an object')
        identity = entry.get('id', '')
        if not isinstance(identity, str) or not ID.fullmatch(identity) or identity in seen:
            raise ValueError(f'{path}: invalid or duplicate entry id')
        seen.add(identity)
        if entry.get('kind') not in KINDS or path.parent.name != KINDS[entry['kind']] or path.stem != identity:
            raise ValueError(f'{path}: id/kind must match the entry path')
        for field in ('title', 'meaning', 'source'):
            if not isinstance(entry.get(field), str) or not entry[field].strip():
                raise ValueError(f'{identity}: missing {field}')
        for field in ('tags', 'related'):
            if not isinstance(entry.get(field), list) or any(not isinstance(x, str) for x in entry[field]):
                raise ValueError(f'{identity}: {field} must contain strings')
        refs = entry.get('lean')
        if not isinstance(refs, list) or not refs:
            raise ValueError(f'{identity}: missing Lean references')
        for ref in refs:
            if not isinstance(ref, dict):
                raise ValueError(f'{identity}: Lean reference must be an object')
            name, module, kind = ref.get('name', ''), ref.get('module', ''), ref.get('kind')
            if not isinstance(name, str) or not isinstance(module, str):
                raise ValueError(f'{identity}: Lean name and module path must be strings')
            module_name = module.removesuffix('.lean').replace('/', '.')
            if not NAME.fullmatch(name) or not NAME.fullmatch(module_name) or not module.endswith('.lean'):
                raise ValueError(f'{identity}: invalid Lean name or module path')
            if kind not in ('declaration', 'namespace', 'module'):
                raise ValueError(f'{identity}: invalid Lean reference kind')
            if not (root / module).is_file() or 'import ' + module_name not in imports:
                raise ValueError(f'{identity}: module {module} is missing from the audited umbrella')
            if kind == 'module' and name != module_name:
                raise ValueError(f'{identity}: module name and path disagree')
        review = entry.get('review', {})
        if not isinstance(review, dict) or not isinstance(review.get('human_reviewed'), bool) or not isinstance(review.get('reviewers'), list) or any(not isinstance(x, str) or not x.strip() for x in review['reviewers']):
            raise ValueError(f'{identity}: invalid human review record')
        if review.get('human_reviewed') and not review.get('reviewers'):
            raise ValueError(f'{identity}: human review requires named reviewers')
        check = entry.get('check', {})
        if not isinstance(check, dict) or check.get('status') != 'unchecked':
            raise ValueError(f'{identity}: current verification belongs in CI evidence; '
                             'retain imported receipts in historical_checks')
        history = entry.get('historical_checks', [])
        if not isinstance(history, list):
            raise ValueError(f'{identity}: invalid historical check records')
        for check in history:
            if not isinstance(check, dict) or check.get('status') != 'machine-checked':
                raise ValueError(f'{identity}: unsupported historical check status')
            if not re.fullmatch(r'[0-9a-f]{40}', check.get('dovetail_commit') or '') or not check.get('lean_toolchain'):
                raise ValueError(f'{identity}: historical check needs a pinned commit and toolchain')
            for declaration in check.get('declarations', []):
                if not declaration.get('found') or set(declaration.get('axioms', [])) - ALLOWED_AXIOMS:
                    raise ValueError(f'{identity}: historical check contains failed or disallowed declarations')
        template = entry.get('template')
        if entry['kind'] == 'template':
            if not isinstance(template, dict):
                raise ValueError(f'{identity}: missing template')
            if template.get('validated'):
                raise ValueError(f'{identity}: legacy template validation flag is not instance evidence')
            for section in ('spec', 'reference'):
                files = template.get(section, {}).get('files', {})
                if not isinstance(files, dict) or any(not isinstance(s, str) for s in files.values()):
                    raise ValueError(f'{identity}: invalid template source files')
                for source in files.values():
                    # keep: Check literal repository imports in these source skeletons.
                    # Placeholder imports are resolved only when instantiating a template.
                    for module in re.findall(r'(?m)^\s*(?:public\s+)?(?:meta\s+)?import\s+'
                                             r'(?:all\s+)?(Dovetail(?:\.[A-Za-z_]\w*)+)\b', source):
                        if not (root / (module.replace('.', '/') + '.lean')).is_file() or 'import ' + module not in imports:
                            raise ValueError(f'{identity}: template imports unavailable module {module}')
            manifest = template.get('reference', {}).get('manifest')
            if manifest:
                for key in ('module', 'bundle', 'certificate'):
                    expanded = re.sub(r'@@[a-z_]+@@', 'Dovetail.Placeholder', manifest.get(key, ''))
                    if not NAME.fullmatch(expanded):
                        raise ValueError(f'{identity}: invalid reference manifest {key}')
            if template.get('kind') == 'certified':
                if not isinstance(manifest, dict):
                    raise ValueError(f'{identity}: certified template needs a reference manifest')
                matches = []
                for path in (root / 'protocols').rglob('*.json'):
                    candidate = json.loads(path.read_text())
                    if all(candidate.get(key) == manifest.get(key)
                           for key in ('module', 'bundle', 'certificate')):
                        matches.append(candidate)
                if len(matches) != 1 or matches[0] != manifest:
                    raise ValueError(f'{identity}: certified template differs from its protocol manifest')
        entries.append(entry)
    if not entries:
        raise ValueError('Library has no entries')
    for entry in entries:
        missing = set(entry['related']) - seen
        if missing:
            raise ValueError(f"{entry['id']}: unknown related entries {sorted(missing)}")
    return sorted(entries, key=lambda e: (list(KINDS).index(e['kind']), e.get('rank') or 999, e['id']))


def catalog(entries):
    lines = ['# Dovetail library', '', '<!-- Generated by scripts/library.py; do not edit. -->', '',
             'Entries under `library/entries/` describe properties, proofs, primitives and templates.',
             'Regenerate this page with `python3 scripts/library.py`; validate metadata and generated',
             'files with `python3 scripts/library.py --check`.', '',
             'Current reference checks run as part of Core validation, after the production build and',
             'axiom audit. They check that names exist in the declared modules. They do not establish',
             'that a summary faithfully describes a theorem or that a protocol satisfies a new request.',
             'The imported machine-check records below have unverified provenance; their recorded',
             'commit may omit changes that were present in the original checker workspace.',
             'Human review is separate and must name its reviewers.', '',
             'See the [contribution and review workflow](LIBRARY_CONTRIBUTIONS.md) and',
             '[source-bound validation evidence](reference/VALIDATION_EVIDENCE.md).', '',
             'Incomplete templates with missing formalization dependencies are preserved under',
             '[library/proposals](../library/proposals/README.md) and excluded from this catalog.', '',
             f'{len(entries)} entries; {sum(bool(e["review"]["human_reviewed"]) for e in entries)} human reviewed.', '']
    previous = None
    for entry in entries:
        if entry['kind'] != previous:
            previous = entry['kind']
            lines += ['## ' + KINDS[previous].title(), '']
        identity = entry['id']
        lines += [f'### {entry["title"]}', '', f'`{identity}` · source `{entry["source"]}`', '']
        review = entry['review']
        lines += ['**Human review.** ' + (', '.join(review['reviewers']) if review['human_reviewed'] else 'Not human reviewed.'), '']
        for check in entry.get('historical_checks', []):
            lines += [f'**Historical machine check (unverified provenance).** `{check["dovetail_commit"]}` with `{check["lean_toolchain"]}`; '
                      'this is not verification of the current entry.', '']
        lines += [entry['meaning'], '']
        if entry.get('boundary'):
            lines += ['**Boundary.** ' + entry['boundary'], '']
        lines += ['**Lean references.** ' + ', '.join(
            f'[`{r["name"]}`](../{r["module"]}) ({r["kind"]})' for r in entry['lean']), '']
        if entry['related']:
            lines += ['**Related entries.** ' + ', '.join(f'`{x}`' for x in entry['related']), '']
    return '\n'.join(lines)


def lean_checks(entries):
    refs = sorted({(r['name'], r['module'][:-5].replace('/', '.'), r['kind'])
                   for e in entries for r in e['lean']})
    rows = ',\n'.join(f'    (`{name}, `{module}, "{kind}")' for name, module, kind in refs)
    return '''import Dovetail
import Lean

/- Generated by scripts/library.py; do not edit.
   The production axiom audit checks proofs; this checks catalog reference identity. -/
open Lean in
run_cmd do
  let env ← getEnv
  let references : Array (Name × Name × String) := #[
''' + rows + ''']
  for (name, moduleName, kind) in references do
    unless env.header.moduleNames.contains moduleName do
      throwError "Library module {moduleName} is not imported"
    if kind == "declaration" then
      let some info := env.find? name | throwError "Unknown library declaration {name}"
      if info.isUnsafe then throwError "Unsafe library declaration {name}"
      let some index := env.getModuleIdxFor? name | throwError "No defining module for {name}"
      unless env.header.moduleNames[index.toNat]! == moduleName do
        throwError "Library declaration {name} is not defined in {moduleName}"
    else if kind == "namespace" then
      unless env.constants.toList.any (fun (n, _) => name.isPrefixOf n &&
          match env.getModuleIdxFor? n with
          | some index => env.header.moduleNames[index.toNat]! == moduleName
          | none => false) do
        throwError "Library namespace {name} has no declarations in {moduleName}"
  logInfo m!"Library reference checks passed for {references.size} references."
'''


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check', action='store_true', help='compare generated files without writing')
    args = parser.parse_args()
    entries = load_entries()
    for name, expected in {'docs/LIBRARY.md': catalog(entries), 'tests/LibraryReferences.lean': lean_checks(entries)}.items():
        path = ROOT / name
        if args.check:
            if not path.exists() or path.read_text() != expected:
                raise SystemExit(f'{name} is stale; run python3 scripts/library.py')
        else:
            path.write_text(expected)
    print(f'Library metadata and generated files: {len(entries)} entries')


if __name__ == '__main__':
    main()
