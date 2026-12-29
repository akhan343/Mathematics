"""Check the bridge from the finite Lean reduction to the two integer replays.

Use after computation/replay.py. That program recomputes the baseline bounds.
This program checks the extension and compares dimensions with the Lean list.
"""
import argparse
import csv
from pathlib import Path
import re
import subprocess

here = Path(__file__).resolve().parent
root = here.parent


def unique(values, size):
    seq = list(values)
    if len(set(seq)) != size or len(seq) != size:
        raise ValueError(f"expected {size} distinct dimensions, got {len(set(seq))}/{len(seq)}")
    return set(seq)


def bridge():
    source = (root/'FR09'/'Needed.lean').read_text()
    match = re.search(r'def needed : List Nat :=\s*\[([0-9,\s]+)\]', source)
    if match is None:
        raise ValueError("cannot read Lean hypothesis list")
    need = unique(map(int, match[1].split(',')), 995)
    if any(d % 2 == 0 or not 291 <= d <= 8192 for d in need):
        raise ValueError('invalid hypothesis')
    with (root/'catalogue'/'coverage.csv').open() as f:
        index = {int(r['d']) for r in csv.DictReader(f) if int(r['d']) % 2 and not r['lean']}
    if need != index:
        raise ValueError('catalogue differs from the Lean list')
    old = []
    for batch in sorted((root/'computation'/'data').glob('*.txt')):
        raw = [int(line.split(maxsplit=1)[0]) for line in batch.read_text().splitlines()]
        with batch.with_suffix('.csv').open() as f:
            if raw != [int(r['d']) for r in csv.DictReader(f)]:
                raise ValueError(batch)
        old.extend(raw)
    prior = unique(old, 2612) & need
    if len(prior) != 459 or max(prior) > 4096:
        raise ValueError('baseline changed')
    extra = unique((int(p.stem) for p in (here/'full').glob('*.txt')), 3)
    small = unique((int(p.stem) for p in (here/'candidates').glob('*.txt')), 533)
    targets = unique(map(int, (here/'targets.txt').read_text().split()), 536)
    if need - prior != targets or targets != extra | small or extra != {4131,6425,7803}:
        raise ArithmeticError('missing or unexpected cases')
    print('995 odd cases in the Lean reduction = 459 baseline + 3 full + 533 reduced', flush=True)
    reduced = (root/'FR09'/'Residual.lean').read_text()
    match = re.search(r'def residualCases : List Nat :=\s*\[([0-9,\s]+)\]', reduced)
    if match is None:
        raise ValueError('cannot read final hypothesis list')
    final = unique(map(int, match[1].split(',')), 437)
    with (root/'catalogue'/'final.csv').open() as f:
        latest = {int(r['d']) for r in csv.DictReader(f) if int(r['d']) % 2 and not r['lean']}
    if final != latest or not final <= need or final & extra != {6425}:
        raise ValueError(f'final partition changed: {final & extra}')
    sizes = tuple(len(final & block) for block in (prior, extra, small))
    if sizes != (156, 1, 280):
        raise ValueError(sizes)
    print('437 remaining odd cases = 156 baseline + 1 full + 280 reduced',flush=True)
    return sorted(extra), sorted(small)


def read_record(path, d):
    lines = path.read_text().splitlines()
    if len(lines) != 1 or int(lines[0].split(maxsplit=1)[0]) != d:
        raise ValueError(path)
    return lines[0] + '\n'


def compare(command, records, report, indices):
    out = subprocess.run(command, text=True, input=records,
                         stdout=subprocess.PIPE, check=True).stdout
    if out != report.read_text():
        raise ArithmeticError(f'calculated bounds differ from {report}')
    if [int(line.split(',')[0]) for line in out.splitlines() if line[0].isdigit()] != indices:
        raise ValueError('dimension mismatch in checker output')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--sets-only', action='store_true')
    parser.add_argument('full', nargs='?', type=Path)
    parser.add_argument('reduced', nargs='?', type=Path)
    args = parser.parse_args()
    extra, small = bridge()
    if not args.sets_only:
        if not args.full or not args.reduced:
            parser.error('supply both checker executables')
        for d in extra:
            p = here/'full'/f'{d}.txt'
            compare([args.full.resolve(),str(d),str(d)], read_record(p,d),
                    p.with_suffix('.csv'), [d])
            print(f'{d} full certificate passed', flush=True)
        records = ''.join(read_record(here/'candidates'/f'{d}.txt',d) for d in small)
        compare([args.reduced.resolve()], records, here/'bounds.csv', small)
        print('533 reduced certificates passed with matching integer bounds')

