#!/usr/bin/env bash
# Check that the library and GPSolution.lean agree with the frozen GPChallenge.lean, term by term.
# * Every definition, structure, constructor and recursor `GPChallenge.x` must have a copy `GPFilament.x`
#   in the library, with the same type and value. The library may contain more.
# * The library must have both main theorems as `GPFilament.x`, with the statements in GPChallenge.lean.
# * GPSolution.lean must repeat every definition and prove exactly the two theorems.
# Terms are compared as the kernel sees them. Notation, attributes and docstrings are not compared.
# GPChallenge and GPSolution use the same names, so each is listed by its own Lean process.
# Run `lake build GPFilament GPChallenge GPSolution` first.
set -euo pipefail
cd "$(dirname "$0")/.."
sha256sum --check --strict --quiet GPChallenge.lean.sha256
# The checks read the compiled files, so these must belong to the present sources.
lake build --no-build -q GPFilament GPChallenge GPSolution > /dev/null 2>&1 ||
  { echo "::error::the build is missing or out of date: run lake build GPFilament GPChallenge GPSolution"; exit 1; }
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

cat > "$tmp/Dump.lean" <<'LEAN'
open Lean Elab Command

namespace GPStatementCheck

/-- An unambiguous form of a name: `~` for names in the namespace `root`, written relative to it, and `@`
for all others; then the components, a string with its length and a number with `#`. -/
def key (root n : Name) : String :=
  let parts (n : Name) : String := String.join <| n.components.map fun
    | .str _ s => s!"{s.length}'{s}"
    | .num _ k => s!"#{k}"
    | .anonymous => ""
  if root.isPrefixOf n then "~" ++ parts (n.replacePrefix root .anonymous) else "@" ++ parts n

structure State where
  ids : Std.HashMap ExprStructEq Nat := {}
  nodes : Array String := #[]

/-- Write a term as a list of numbered nodes, each shared subterm once. Names are written
by `key`. The names of bound variables are dropped, their binder kinds are kept, and
the small proofs that Lean moves out of a definition into lemmas `x._proof_n` are put back. -/
partial def write (env : Environment) (root : Name) (e : Expr) : StateM State Nat := do
  if let some i := (← get).ids[(⟨e⟩ : ExprStructEq)]? then return i
  let name := key root
  let node (s : String) : StateM State Nat := do
    let i := (← get).nodes.size
    modify fun st => { ids := st.ids.insert ⟨e⟩ i, nodes := st.nodes.push s }
    return i
  if let .const n ls := e.getAppFn then
    if let .str _ last := n then
      if last.startsWith "_proof_" then
        if let some (.thmInfo c) := env.find? n then
          return ← write env root ((c.value.instantiateLevelParams c.levelParams ls).beta e.getAppArgs)
  match e with
  | .bvar i => node s!"var {i}"
  | .sort l => node s!"sort {l}"
  | .const n ls => node s!"const {name n} {ls}"
  | .app f a => let i ← write env root f; let j ← write env root a; node s!"app {i} {j}"
  | .lam _ t b k => let i ← write env root t; let j ← write env root b; node s!"fun {repr k} {i} {j}"
  | .forallE _ t b k =>
    let i ← write env root t; let j ← write env root b; node s!"forall {repr k} {i} {j}"
  | .letE _ t v b d =>
    let i ← write env root t; let j ← write env root v; let k ← write env root b
    node s!"let {d} {i} {j} {k}"
  | .lit (.natVal n) => node s!"nat {n}"
  | .lit (.strVal s) => node s!"str {repr s}"
  | .proj n i b => let j ← write env root b; node s!"proj {name n} {i} {j}"
  | .mdata d b => let j ← write env root b; node s!"mdata {d.entries.map (·.1)} {j}"
  | .fvar _ | .mvar _ => node "invalid"

def term (env : Environment) (root : Name) (e : Expr) : String :=
  "; ".intercalate ((write env root e).run {}).2.nodes.toList

/-- Parsers, macros and printers that a `notation` command creates. -/
def isNotation (c : ConstantInfo) : Bool :=
  match c.type.getAppFn with
  | .const n _ => [``Lean.ParserDescr, ``Lean.TrailingParserDescr, ``Lean.Macro,
      ``Lean.PrettyPrinter.Unexpander].contains n
  | _ => false

/-- One line `label | name | kind | universes | type | value` for a declaration. -/
def line (env : Environment) (label : String) (root n : Name) (c : ConstantInfo) : String :=
  let t := term env root
  let (kind, value) := match c with
    | .defnInfo d => ("def", t d.value)
    | .thmInfo _ => ("theorem", "")
    | .inductInfo d => ("inductive", s!"{d.numParams} {d.numIndices} {d.ctors.map (key root)}")
    | .ctorInfo d => ("constructor", s!"{d.cidx} {d.numParams} {d.numFields}")
    | .recInfo d => ("recursor", " / ".intercalate (d.rules.map fun (r : RecursorRule) => t r.rhs))
    | _ => ("other", "")
  s!"DECL\t{label}\t{key root n}\t{kind}\t{c.levelParams}\t{t c.type}\t{value}"

/-- List the declarations `root.x` of the module `m`. If `copy` is given, list also the declarations
`copy.x` of the same names, from any module. -/
def dump (m root : Name) (copy : Option Name := none) : CommandElabM Unit := do
  let env ← getEnv
  let some i := env.getModuleIdx? m | throwError "module {m} is not imported"
  for n in env.header.moduleData[i.toNat]!.constNames do
    if n.isInternal then continue
    let some c := env.find? n | throwError "{n} not found"
    if isNotation c then continue
    IO.println (line env "source" root n c)
    if let some r := copy then
      let n' := n.replacePrefix root r
      if let some c' := env.find? n' then IO.println (line env "copy" r n' c')

end GPStatementCheck

open GPStatementCheck
LEAN
{ echo "import Lean"; echo "import GPChallenge"; echo "import GPFilament"; cat "$tmp/Dump.lean"
  echo 'run_cmd dump `GPChallenge `GPChallenge (some `GPFilament)'; } > "$tmp/A.lean"
{ echo "import Lean"; echo "import GPSolution"; cat "$tmp/Dump.lean"
  echo 'run_cmd dump `GPSolution `GPChallenge'; } > "$tmp/B.lean"

cat > "$tmp/compare.py" <<'PY'
import re, sys
THEOREMS = ["vortex_filament", "vortex_filament_refined"]
bad = []


def key(name):
    return "~" + "".join(f"{len(c)}'{c}" for c in name.split("."))


def show(k):
    return ".".join(c or n for c, n in re.findall(r"\d+'([^'#]*?)(?=\d+'|#|$)|(#\d+)", k)) or k


def read(path):
    lists = {"source": {}, "copy": {}}
    for line in open(path, encoding="utf8"):
        if line.startswith("DECL\t"):
            _, label, name, *rest = line.rstrip("\n").split("\t")
            if name in lists[label]:
                bad.append(f"{show(name)} is listed twice")
            lists[label][name] = rest
        elif line.strip():
            bad.append("Lean: " + line.strip()[:300])
    return lists["source"], lists["copy"]


source, copies = read(sys.argv[1])
theorems = {n: source.pop(key(n), None) for n in THEOREMS}
if any(t is None or t[0] != "theorem" for t in theorems.values()) or len(source) < 25:
    bad.append(f"GPChallenge.lean: only {len(source)} definitions, or a main theorem is missing")
proved = []
for n, t in theorems.items():
    c = copies.pop(key(n), None)
    if c is None:
        bad.append(f"the library is missing GPFilament.{n}")
    elif c != t:
        bad.append(f"GPFilament.{n} is not the theorem of GPChallenge.lean")
    else:
        proved.append(n)
bad += [f"the library has no copy of {show(n)}" for n in source.keys() - copies.keys()]
bad += [f"GPFilament.{show(n)} differs from GPChallenge.lean" for n in source.keys() & copies.keys()
        if source[n] != copies[n]]
solution, _ = read(sys.argv[2])
found = {n: solution.pop(key(n), None) for n in THEOREMS}
bad += [f"{n} in GPSolution.lean is missing or is not the theorem of GPChallenge.lean" for n in THEOREMS
        if found[n] != theorems[n]]
bad += [f"GPSolution.lean has no {show(n)}" for n in source.keys() - solution.keys()]
bad += [f"GPSolution.lean has {show(n)}, which is not in GPChallenge.lean" for n in solution.keys() - source.keys()]
bad += [f"{show(n)} in GPSolution.lean differs from GPChallenge.lean" for n in source.keys() & solution.keys()
        if source[n] != solution[n]]
if bad:
    print("\n".join("::error::" + b for b in sorted(bad)))
    sys.exit(1)
print(f"OK: the library repeats the {len(source)} declarations of GPChallenge.lean")
print(f"main theorems in the library: {', '.join(proved)}")
print("OK: GPSolution.lean repeats the declarations and states both theorems")
PY
lake env lean "$tmp/A.lean" > "$tmp/A.txt" & a=$!
lake env lean "$tmp/B.lean" > "$tmp/B.txt" & b=$!
wait $b || { cat "$tmp/B.txt"; exit 1; }
wait $a || { cat "$tmp/A.txt"; exit 1; }
python3 "$tmp/compare.py" "$tmp/A.txt" "$tmp/B.txt"
