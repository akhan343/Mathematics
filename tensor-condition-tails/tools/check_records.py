"""Check consistency of the recorded Lean results without executing Lean.

This checks record integrity. Rebuild and replay to check the proofs.
"""
from pathlib import Path
import re
import json
import csv
import gzip
import hashlib

root = Path(__file__).resolve().parents[1]
logs = root/'logs'
def require(claim, what):
    if not claim:
        raise ValueError(what)

log = (logs/'axioms.log').read_text()
sources = list((root/'lean').rglob('*.lean'))
records = {a:int(b) for a,b in re.findall(r'^(TR05[.\w]*) checked (\d+) declarations',log,re.M)}
mods = {'.'.join(p.relative_to(root/'lean').with_suffix('').parts):p for p in sources}
require(mods.keys() == records.keys(),'compiled module set')
require(f'Passed. Checked {sum(records.values())} declarations in {len(records)} project modules.' in log,
        'axiom audit count')
need = re.findall(r'^#print axioms (\S+)',(root/'Audit.lean').read_text(),re.M)
printed = {name:set(axes.split(', ')) for name,axes in re.findall(
        r"^'(\S+)' depends on axioms: \[([^\]]+)\]",log,re.M)}
for name in re.findall(r"^'(\S+)' does not depend on any axioms",log,re.M):
    printed[name] = set()
with (logs/'closure.tsv').open() as t:
    rows = list(csv.DictReader(t,delimiter='\t'))
require(len(set(need))==len(need)==len(rows)==len(printed),'root count')
for row in rows:
    n = row['theorem']
    require(n in need and n in printed,'unknown root')
    require(set(filter(None,row['axioms'].split(','))) == printed[n],n)
require(set.union(*printed.values()) <= {'propext','Quot.sound','Classical.choice'},'axioms')
with gzip.open(logs/'constants.jsonl.gz','rt') as t:
    graph = [json.loads(s) for s in t]
indices = {n:i for i,(n,_,_,_) in enumerate(graph)}
require(len(indices) == len(graph),'duplicate names')
require(set(need) <= indices.keys(),'missing theorem')
require({n for n,_,a,_ in graph if a} == set.union(*printed.values()),'graph axioms')
require(all(0 <= j < len(graph) for _,_,_,ds in graph for j in ds),'invalid edge')
for row in rows:
    n = row['theorem']
    todo = [indices[n]]
    reached = set()
    while todo:
        j = todo.pop()
        if j in reached:
            continue
        reached.add(j)
        todo.extend(graph[j][3])
    require(len(reached)==int(row['kernel_constants']),n+' size')
    require(len({graph[j][1] for j in reached})==int(row['modules']),n+' modules')
    require({graph[j][0] for j in reached if graph[j][2]}==printed[n],n+' dependencies')
print('Graph agrees with printed axioms for all',len(rows),'public theorems.')
print(len(graph),'kernel constants,',len(mods),'local modules,',sum(records.values()),'local declarations.')
if (logs/'lean4lean.log').exists():
    kernel = (logs/'lean4lean.log').read_text()
    done = re.findall(r'^Passed (TR05[.\w]*)$',kernel,re.M)
    for module,digest in re.findall(r'^Checking (TR05[.\w]*) (\w+)$',kernel,re.M):
        require(hashlib.sha256(mods[module].read_bytes()).hexdigest()==digest,module+' digest')
    print('Independent replay records for',len(set(done)),'of',len(mods),'local modules.')
    from collections import Counter
    require(Counter(done)==Counter(mods.keys()),'replay coverage')
    require(Counter(re.findall(r'^replaying (TR05[.\w]*)$',kernel,re.M)) == Counter(done),
            'checker module list')
    require(Counter(re.findall(r'^Checking (TR05[.\w]*) ',kernel,re.M))==Counter(done),
            'source digests')
    with (logs/'inventory.tsv').open() as t:
        items = list(csv.DictReader(t, delimiter='\t'))
    require(Counter(i['module'] for i in items)==Counter(records),'constant inventory')
    replayed = Counter((k,n.strip('[]')) for k,n in re.findall(r'^adding (\w+) (.*)$',kernel,re.M))
    expected = Counter((i['kind'],i['name']) for i in items
                       if i['mode']=='safe' and i['kind'].endswith('Decl'))
    require(replayed == expected,'declaration additions')
    total = sum(expected.values())
    require(f'checked {total} declarations' in kernel,'replay count')
    generated = [i for i in items if i['kind'] in ('constructor','recursor')]
    skipped = [i for i in items if i['mode']!='safe']
    require(total + len(generated) + len(skipped)==len(items),'replay accounting')
    for i in skipped:
        require(i['name'] not in indices, 'skipped constant in proof graph')
    print(total,'replayed additions matched by name, kind and multiplicity, including',
          sum(v for (k,_),v in expected.items() if k=='thmDecl'),'theorem declarations.')
    print(len(generated),'constructors and recursors checked with inductives.')
    print(len(skipped),'compiler helpers outside the graph skipped by Lean4Lean.')
    for i in skipped:
        print(i['mode'],i['name'])
