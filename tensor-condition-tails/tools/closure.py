"""Validate, condense and index the graph produced by Dependencies.lean."""
import gzip
import json
from pathlib import Path
import re

root = Path(__file__).resolve().parents[1]
file = root / '.lake/tr05-dependencies.jsonl'
roots = re.findall(r'^#print axioms (.*)$',(root / 'Audit.lean').read_text(),re.M)
graph = {}
with file.open() as stream:
    for line in stream:
        name, mod, ax, deps = json.loads(line)
        if name in graph:
            raise ValueError('duplicate '+name)
        graph[name] = (mod,ax,deps)
names = sorted(graph)
numbers = {name:i for i,name in enumerate(names)}
allowed = {'propext','Classical.choice','Quot.sound'}
axioms = {x for x,(_,a,_) in graph.items() if a}
if not axioms <= allowed:
    raise ValueError(axioms)
if not roots or not set(roots) <= graph.keys():
    raise ValueError('incomplete roots')
adj = [sorted(numbers[d] for d in graph[name][2]) for name in names]
seen_all = set()
with (root / 'logs/closure.tsv').open('w') as table:
    print('theorem','kernel_constants','modules','axioms',sep='\t',file=table)
    for theorem in roots:
        seen = set()
        todo = [numbers[theorem]]
        while todo:
            i = todo.pop()
            if i in seen:
                continue
            seen.add(i)
            todo.extend(adj[i])
        seen_all.update(seen)
        ax = ','.join(sorted(a for a in axioms if numbers[a] in seen))
        print(theorem,len(seen),len({graph[names[i]][0] for i in seen}),ax,sep='\t',file=table)
if len(seen_all) != len(names):
    raise ValueError('unreachable names in graph')
with gzip.GzipFile(filename=str(root/'logs/constants.jsonl.gz'),mode='wb',mtime=0) as out:
    for n,row in zip(names,adj):
        s = json.dumps([n,graph[n][0],graph[n][1],row],separators=(',',':'),ensure_ascii=False)
        out.write(s.encode()+b'\n')
print('Theorems',len(roots),'constants',len(names),'axioms',sorted(axioms))
