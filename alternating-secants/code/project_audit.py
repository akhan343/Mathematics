"""Check dependency revisions and coverage of the standalone Lean source tree.

Run in the extracted project, after Lake has fetched the pinned packages.
Use --audit after executing Audit.lean and Walk.lean. These checks are
additional bookkeeping. Only the Lean project supplies mathematical proofs.
"""
from pathlib import Path
import argparse
import json
import re
import subprocess


def run(*args):
    return subprocess.check_output(args, text=True).strip()


def require(condition, message):
    if not condition:
        raise ValueError(message)


def packages():
    lean = run('lean', '--version')
    pin = Path('lean-toolchain').read_text().strip().split(':v')[-1]
    require('version ' + pin in lean, 'Lean toolchain mismatch')
    print(lean)
    print(run('lake', '--version'))
    manifest = json.loads(Path('lake-manifest.json').read_text())
    for dep in manifest['packages']:
        name, rev = dep['name'], dep['rev']
        path = Path('.lake') / 'packages' / name
        require(dep['type'] == 'git' and re.fullmatch('[0-9a-f]{40}', rev), name)
        git = ('git', '-C', str(path))
        require(run(*git, 'rev-parse', 'HEAD') == rev, 'revision of ' + name)
        require(not run(*git, 'status', '--porcelain', '--untracked-files=no'),
                'modified tracked files in ' + name)
        print(name, rev, 'tracked checkout clean')


def sources():
    paths = {'.'.join(p.relative_to('lean').with_suffix('').parts): p
             for p in Path('lean').rglob('*.lean')}
    imports = {}
    for name, path in sorted(paths.items()):
        # All project imports are in a conventional header. Limit the scan
        # of generated modules to that header, before the large literals.
        with path.open() as f:
            header = f.read(8192)
        imports[name] = re.findall(r'^(?:public )?import (TR31[.a-zA-Z0-9_]+)', header, re.M)

    def closure(root):
        done, stack = set(), [root]
        while stack:
            name = stack.pop()
            if name not in done:
                done.add(name)
                stack.extend(imports[name])
        return done
    all_modules = closure('TR31')
    require(all_modules == set(paths), 'source files outside the root ' + str(set(paths) - all_modules))
    print(len(all_modules), 'project modules in the TR31 import closure')
    print(len(closure('TR31.Resolution')), 'project modules imported by or including Resolution')
    return all_modules


def compare_logs(names):
    with Path('logs/declarations.tsv').open() as f:
        next(f)
        mods = {line.split('\t')[0] for line in f}
    require(mods <= names, 'unexpected module in declaration audit')
    print(len(mods), 'project modules contributing declarations')
    print('No recorded declarations in', sorted(names - mods))
    with Path('logs/reachable.tsv').open() as f:
        next(f)
        reached = {line.split('\t')[1] for line in f}
    for dep in ('TR31.four_exception', 'TR31.secantDim_eq_secRank',
                'TR31.verified_pieces', 'propext', 'Quot.sound', 'Classical.choice'):
        require(dep in reached, 'missing reachable constant ' + dep)
    print(len(reached), 'distinct constants in the separate dependency walk')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--audit', action='store_true')
    args = parser.parse_args()
    packages()
    modules = sources()
    if args.audit:
        compare_logs(modules)
