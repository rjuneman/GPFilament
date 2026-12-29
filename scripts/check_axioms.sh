#!/usr/bin/env bash
# Check that every declaration of the library GPFilament, of GPSignatures.lean and of GPSolution.lean uses
# only the axioms propext, Classical.choice and Quot.sound: in particular not sorryAx.
# This covers everything they use from GLSolvability.
# Check also, on the modules that Lean has loaded, that
# * GPFilament.lean imports every file in GPFilament/,
# * GPSolution declares both main theorems,
# * no file with placeholder theorems (GPChallenge, or a Challenge file of a dependency) is imported,
# * the declaration `GPFilament.x` of each proved node of notes/BLUEPRINT.md has a signature
#   `GPSignatures.x` that uses it.
# Run `lake build GPFilament GPSignatures GPSolution` first.
set -euo pipefail
cd "$(dirname "$0")/.."
# The checks read the compiled files, so these must belong to the present sources.
lake build --no-build -q GPFilament GPSignatures GPSolution > /dev/null 2>&1 ||
  { echo "::error::the build is missing or out of date: run lake build GPFilament GPSignatures GPSolution"; exit 1; }
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
# The lists are read from files when the check runs: long literals exceed the recursion depth of the elaborator.
find GPFilament -name '*.lean' | sed 's/\.lean$//; s#/#.#g' | LC_ALL=C sort > "$tmp/modules"
python3 - > "$tmp/proved" <<'PY'
import re
for chunk in open('notes/BLUEPRINT.md', encoding='utf8').read().split('\n### ')[1:]:
    key = chunk.split()[0]
    status = re.search(r'^- \*\*Status:\*\* (.+)$', chunk, re.M)[1]
    if not status.startswith('proved'):
        continue
    if not re.match(r'proved \(\d{1,2} \w{3} \d{4}; axioms `', status):
        raise SystemExit(f'{key}: a proved node needs its date and axioms, as in: proved (1 Jan 2027; axioms `propext`, ...)')
    print(re.search(r'^- \*\*Lean:\*\* `GPFilament\.([^`]+)`', chunk, re.M)[1])
PY
cat > "$tmp/CheckAxioms.lean" <<'LEAN'
import Lean
import GPFilament
import GPSignatures
import GPSolution

open Lean Elab Command

/-- The names in a file, one in each line. -/
def readNames (file : System.FilePath) : IO (List Name) := do
  return ((← IO.FS.lines file).toList.filter (· ≠ "")).map String.toName

run_cmd do
  let env ← getEnv
  let sourceModules ← readNames "DIR/modules"
  let provedNames ← readNames "DIR/proved"
  if sourceModules.isEmpty then throwError "no source files were found"
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let mut names : Array Name := #[]
  for m in env.header.moduleNames, d in env.header.moduleData do
    if m == `GPSolution || (`GPSignatures).isPrefixOf m || (`GPFilament).isPrefixOf m then
      names := names ++ d.constNames
  let mut bad : Array String := #[]
  for m in [`GPChallenge, `Challenge] do
    if (env.getModuleIdx? m).isSome then bad := bad.push s!"{m}, which has placeholder theorems, is imported"
  for n in [`GPChallenge.vortex_filament, `GPChallenge.vortex_filament_refined] do
    let isTheorem := match env.find? n with
      | some (.thmInfo _) => true
      | _ => false
    unless isTheorem && env.getModuleIdxFor? n == env.getModuleIdx? `GPSolution do
      bad := bad.push s!"GPSolution does not declare the theorem {n}"
  let some root := env.getModuleIdx? `GPFilament | throwError "GPFilament is not loaded"
  let direct := env.header.moduleData[root.toNat]!.imports.map (·.module)
  for m in sourceModules do
    unless (env.getModuleIdx? m).isSome && direct.contains m do
      bad := bad.push s!"GPFilament.lean does not import {m}"
  for m in env.header.moduleNames do
    if (`GPFilament).isPrefixOf m && m != `GPFilament && !sourceModules.contains m then
      bad := bad.push s!"{m} is loaded but has no source file"
  for n in provedNames do
    let ok : Bool := match env.find? (`GPSignatures ++ n) with
      | some c => (c.value? (allowOpaque := true)).any (·.getUsedConstants.contains (`GPFilament ++ n))
      | none => false
    unless ok do bad := bad.push s!"GPSignatures.lean has no compiled signature that uses {n}"
  let mut used : NameSet := {}
  for n in names do
    for a in ← collectAxioms n do
      used := used.insert a
      unless allowed.contains a do bad := bad.push s!"{n} uses {a}"
  unless bad.isEmpty do throwError ("the check failed\n" ++ "\n".intercalate bad.toList)
  if names.size < sourceModules.length then throwError "only {names.size} declarations were checked"
  logInfo m!"OK: {names.size} declarations in {sourceModules.length} modules use only {used.toList}; {provedNames.length} proved nodes have a signature"
LEAN
sed -i "s#DIR/#$tmp/#" "$tmp/CheckAxioms.lean"
lake env lean "$tmp/CheckAxioms.lean"
