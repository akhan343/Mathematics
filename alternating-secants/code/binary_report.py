"""Turn saved clean-build logs into a per-module timing and coverage table.

Run at the project root after the binary and ordinary certificate builds.
This is a diagnostic on the archived logs. Run Lake to recheck the proofs.
"""
from argparse import ArgumentParser
import csv
from math import comb
from pathlib import Path
import re
import sys


def require(condition, label):
    if not condition:
        raise ValueError(label)


def cases():
    for first in range(0, 1045, 10):
        keys = [f'leaf-{i:04d}' for i in range(first, min(first+10, 1045))]
        theorems = [f'TR31.Binary.Leaf{k[-4:]}.valid' for k in keys]
        yield f'TR31.Binary.Leaves{first:04d}', keys, theorems
    for p, high in [(4, 26), (5, 20), (6, 18), (7, 17), (8, 17)]:
        for n in range(max(9, 2*p), high+1):
            if comb(n, p) < 6000:
                module = f'TR31.Direct.P{p}N{n}'
                yield module, [f'direct-{p}-{n}'], [module+'.valid']


def independent(path):
    result = {}
    pattern = r'^OK (\S+) p (\d+) n (\d+) order (\d+) det_mod_2 1$'
    for label, p, n, m in re.findall(pattern, path.read_text(), flags=re.M):
        require(label not in result, label+' repeated')
        require(0 < int(m) <= comb(int(n), int(p)), label+' impossible size')
        result[label] = int(m)
    require(len(result) == 1087, 'incomplete independent checks')
    return result


def records(root, partial):
    sizes = independent(root/'binary-independent.log')
    logs = '\n'.join((root/(s+'-clean-kernel.log')).read_text() for s in ('binary', 'direct'))
    pattern = r'Built (TR31\.(?:Binary\.Leaves\d+|Direct\.P\d+N\d+)) \(([\d.]+)(ms|s)\)'
    times = {}
    for module, duration, units in re.findall(pattern, logs):
        times[module] = float(duration) * (0.001 if units == 'ms' else 1)
    deps = set()
    pattern = r"'(TR31\.(?:Binary\.Leaf\d+|Direct\.P\d+N\d+)\.valid)' depends on axioms: \[([^\]]*)\]"
    for name, axioms in re.findall(pattern, logs):
        require(set(x.strip() for x in axioms.split(',')) ==
                {'propext', 'Classical.choice', 'Quot.sound'}, name+' unexpected axioms')
        deps.add(name)
    for module, keys, theorems in cases():
        if partial and (module not in times or not all(k in deps for k in theorems)):
            continue
        require(module in times, 'no fresh build time for '+module)
        for theorem in theorems:
            require(theorem in deps, 'no axiom output for '+theorem)
        ms = [sizes[k] for k in keys]
        yield module, len(keys), sum(ms), max(ms), round(times[module], 3)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--logs', type=Path, default=Path('logs'))
    parser.add_argument('--partial', action='store_true', help='only show completed modules')
    args = parser.parse_args()
    rows = list(records(args.logs, args.partial))
    writer = csv.writer(sys.stdout, lineterminator='\n')
    writer.writerow(['module', 'tests', 'columns', 'largest_order', 'lake_seconds'])
    writer.writerows(rows)
    print('Recorded', len(rows), 'modules and', sum(r[1] for r in rows), 'tests', file=sys.stderr)


if __name__ == '__main__':
    main()
