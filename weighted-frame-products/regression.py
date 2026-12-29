#!/usr/bin/env python3
"""Recheck the small archives and regenerate Lean data in a temporary directory.

Python 3.10+, standard library. The full grid checks and Lean build are separate.
"""
from hashlib import sha256
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent


def check_sources():
    entries = {}
    for line in (ROOT / 'logs/sources.sha256').read_text().splitlines():
        digest, name = line.split('  ', 1)
        path = Path(name)
        if path in entries or sha256((ROOT / path).read_bytes()).hexdigest() != digest:
            raise ValueError(name)
        entries[path] = digest
    all_files = {p.relative_to(ROOT) for p in (ROOT / 'FR09').glob('*.lean')}
    all_files.update(map(Path, ('Audit.lean', 'FR09.lean', 'lean-toolchain',
                                'lakefile.toml', 'lake-manifest.json')))
    if set(entries) != all_files:
        raise ValueError('source list mismatch')
    print(len(entries), 'source and build inputs match logs/sources.sha256')


def run(*args, cwd=ROOT, compare=None, quiet=False):
    data = subprocess.check_output([sys.executable, '-B', *args], cwd=cwd)
    if compare is not None:
        if data.splitlines() != (ROOT / compare).read_bytes().splitlines():
            raise ValueError(f'output from {args[0]} differs from {compare}')
        print(args[0], 'matches', compare)
    elif not quiet:
        print(data.decode().rstrip())


def regenerate(tmp):
    for name in ('designs', 'orbits', 'pairs', 'cross', 'catalogue', 'reduced'):
        shutil.copytree(ROOT / name, tmp / name, ignore=shutil.ignore_patterns('__pycache__'))
    (tmp / 'FR09').mkdir()
    for command in (
        'designs/index.py', 'catalogue/emit.py', 'orbits/emit.py 77 209 253 259 185 267 377 483',
        'catalogue/interval.py', 'pairs/emit.py', 'catalogue/coverage.py',
        'catalogue/partition.py', 'cross/emit.py', 'catalogue/final.py',
    ):
        run(*command.split(), cwd=tmp, quiet=True)
    original = {p.name: p.read_bytes() for p in (ROOT / 'FR09').glob('*.lean')}
    rebuilt = {p.name: p.read_bytes() for p in (tmp / 'FR09').glob('*.lean')}
    if len(rebuilt) != 38:
        raise ValueError('expected 38 generated Lean files')
    print(len(rebuilt), 'generated Lean files in a fresh directory')
    for name in sorted(rebuilt):
        if original.get(name) != rebuilt.get(name):
            raise ValueError(f'generated source mismatch at {name}')
    for name in ('verified.csv', 'coverage.csv', 'final.csv'):
        if (tmp / 'catalogue' / name).read_bytes() != (ROOT / 'catalogue' / name).read_bytes():
            raise ValueError(name)
    print('Source regeneration and both catalogue joins match byte for byte')


if __name__ == '__main__':
    check_sources()
    for command in (
        'catalogue/generate.py --check', 'catalogue/audit.py',
        'catalogue/coverage.py --check', 'catalogue/final.py --check',
        'reduced/replay.py --sets-only', 'designs/skew/generate.py',
        'designs/symmetric/designs.py', 'designs/symmetric/mathon.py',
    ):
        run(*command.split())
    with tempfile.TemporaryDirectory() as directory:
        regenerate(Path(directory))
    run('exact/check.py', *(f'exact/d{d}.json' for d in (44, 133, 135, 413)),
        compare='logs/entries.txt')
    run('orbits/check.py', compare='logs/orbit-integers.txt')
    for family in ('pairs', 'cross'):
        folder = 'cross/records' if family == 'cross' else 'pairs'
        files = sorted(p.relative_to(ROOT) for p in (ROOT / folder).glob('*.json'))
        run(f'{family}/check.py', *files, compare=f'logs/{family}-integers.txt')
    run('real/check.py', compare='real/bounds.csv')
    run('computation/algebra.py')
    run('computation/reference.py')
    print('Regression checks passed')
