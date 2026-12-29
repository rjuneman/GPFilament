"""Check the planning graph. Requires Python 3.9+. No Lean checking."""
from graphlib import TopologicalSorter
from pathlib import Path
import re

text = (Path(__file__).resolve().parents[1] / 'notes' / 'BLUEPRINT.md').read_text(encoding='utf8')
nodes, files, names, sources = {}, {}, set(), {}
for chunk in text.split('\n### ')[1:]:
    key = chunk.split()[0]
    assert re.fullmatch('[A-Z]+[0-9]+', key) and key not in nodes, key
    def field(label):
        match = re.search(r'^- \*\*' + label + r':\*\* (.+)$', chunk, re.M)
        assert match, (key, label)
        return match[1]
    decl, filename = field('Lean').replace(chr(96),'').split(' · ')
    assert decl not in names and filename.endswith('.lean'), key
    names.add(decl)
    files[key] = filename
    deps = field('Uses')
    nodes[key] = [] if deps == 'none' else deps.split(', ')
    sources[key] = field('Source')
    for label in ['Status','Statement','Mathlib','Proof sketch']:
        field(label)
modules = {f:set() for f in files.values()}
for key, deps in nodes.items():
    assert set(deps) <= nodes.keys(), (key, deps)
    assert len(deps) == len(set(deps)), key
    modules[files[key]].update(files[d] for d in deps if files[d]!=files[key])
order = list(TopologicalSorter(nodes).static_order())
list(TopologicalSorter(modules).static_order())
def ancestors(key):
    seen, todo = set(), [key]
    while todo:
        k = todo.pop()
        if k not in seen:
            seen.add(k)
            todo.extend(nodes[k])
    return seen
main = ancestors('F9')
# Proved results that the main theorems no longer use. No open node may be in this set.
side = {'G5'}
for key in side:
    chunk = text.split('\n### '+key+' ')[1].split('\n### ')[0]
    assert re.search(r'^- \*\*Status:\*\* proved', chunk, re.M), key
assert main == set(nodes)-side, set(nodes)-main
assert ancestors('F10') == set(nodes)-side-{'F9'}
assert nodes['F9'] == ['F10']
challenge = (Path(__file__).resolve().parents[1] / 'GPChallenge.lean').read_text(encoding='utf8')
assert re.findall(r'^theorem (\w+)', challenge, re.M) == ['vortex_filament','vortex_filament_refined']
assert challenge.count('HasFilament L T γ₀ ρ₀ w C ε₀ F') == 2
index = re.findall(r'^\| ((?:Theorem|Lemma|Proposition|Corollary) [\d.]+) · .*? \| \d+ \| (.*?) \|$', text, re.M)
assert len(index)==len(dict(index))==49
for title, ids in index:
    assert set(ids.split(', ')) == {k for k,v in sources.items() if v==title}, title
print(f'{len(nodes)} nodes, {len(modules)} files, {len(index)} numbered results, {len(main)} nodes including F9.')
print('Both graphs are acyclic. One node order follows.')
print(*order)
