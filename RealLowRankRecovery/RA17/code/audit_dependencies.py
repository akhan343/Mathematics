"""Check the materialized list of dependencies from Lean's Walk.lean.

The numeric IDs in adjacency.tsv refer to zero-based rows of reachable.tsv
after the header. This only audits these files. Lean supplies the declarations.
"""
from pathlib import Path
import argparse


def demand(condition, context):
    if not condition:
        raise ValueError(context)


def audit(directory, goal):
    names = []
    counts = []
    axioms = set()
    with (directory/'reachable.tsv').open() as f:
        next(f)
        for line in f:
            _, name, count, kind = line.rstrip('\n').split('\t')
            names.append(name)
            counts.append(int(count))
            demand(kind in ('declaration', 'axiom'), name)
            if kind == 'axiom':
                axioms.add(name)
    demand(names[0] == goal, 'different root')
    demand(axioms == {'Classical.choice', 'propext', 'Quot.sound'}, axioms)
    demand(len(names) == len(set(names)), 'duplicate name')
    edges = []
    with (directory/'adjacency.tsv').open() as f:
        next(f)
        for i,line in enumerate(f):
            source, values = line.rstrip('\n').split('\t')
            neighbors = [int(v) for v in values.split(',')] if values else []
            demand(int(source) == i and len(neighbors) == counts[i], i)
            demand(len(neighbors) == len(set(neighbors)), i)
            demand(all(0 <= j < len(names) for j in neighbors), i)
            edges.append(neighbors)
    demand(len(edges) == len(names), 'incomplete adjacency data')
    project = {line.split('\t')[1] for line in (directory/'declarations.tsv').read_text().splitlines()[1:]}
    seen = {i for i,n in enumerate(names) if n in project}
    demand(len(seen) == len(project), 'missing project declaration')
    todo = list(seen)
    while todo:
        i = todo.pop()
        for j in edges[i]:
            if j not in seen:
                todo.append(j)
                seen.add(j)
    demand(len(seen) == len(names), 'unreachable declaration')
    print('Root', goal)
    print('Verified reachability of', len(seen), 'declarations by', sum(counts), 'edges')
    print('Axioms', sorted(axioms))


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--directory',type=Path,default=Path('logs'))
    p.add_argument('--goal',default='RA17.classification')
    args=p.parse_args()
    audit(args.directory,args.goal)
