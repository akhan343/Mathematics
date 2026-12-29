"""Compare local Lean sources, Lake records and declaration graphs across two builds.

Usage from one working tree: python3 code/compare_builds.py /path/to/other/project
Use check.sh lean in both copies first. Byte-for-byte Lake output equality is
useful for identical local toolchains, dependencies and platforms. It is not
needed to establish mathematical correctness.
"""
from pathlib import Path
import argparse
import filecmp
import json
import hashlib


def demand(test, label):
    if not test:
        raise ValueError(str(label))


def audit(other):
    other = other.resolve()
    demand(other != Path.cwd(), 'two different directories are required')
    sources = sorted(Path('lean').rglob('*.lean'))
    demand(set(sources) == {p.relative_to(other) for p in (other/'lean').rglob('*.lean')},
           'Lean file lists differ')
    scripts = [Path(p) for p in ('Audit.lean','Walk.lean','Statements.lean',
                                  'lakefile.toml','lake-manifest.json','lean-toolchain')]
    for f in sources+scripts:
        demand(filecmp.cmp(f,other/f,shallow=False),f)
    print('Identical Lean sources, audit drivers and package pins')
    for f in sources:
        p = Path('.lake/build/lib/lean') / f.relative_to('lean').with_suffix('.trace')
        a = json.loads(p.read_text())
        b = json.loads((other/p).read_text())
        for key in ('depHash','outputs'):
            demand(a[key] == b[key],(p,key))
    print('Lake dependency and output records agree for', len(sources),'project modules')
    for fn in ('declarations.tsv','reachable.tsv','adjacency.tsv'):
        f=Path('logs',fn)
        demand(filecmp.cmp(f,other/f,shallow=False),f)
        print('Identical',f,'SHA-256',hashlib.sha256(f.read_bytes()).hexdigest())


if __name__ == '__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('other', type=Path)
    audit(parser.parse_args().other)
