"""Check the provenance index against a separate OpenProblemsInNLA checkout."""
import argparse
import hashlib
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parent.parent
PIN = '1842a0db71b340c9e3087d88f78dace3378f20e6'
INDEX = ROOT / 'lean' / 'upstream.tsv'
modules = ['Frames', 'Algebra', 'Differential', 'Charts', 'Fibers', 'Measure', 'Proper', 'Restoration']


def source_index(nla):
    source = nla / 'tensor-computations' / 'TR-06' / 'lean'
    lock = json.loads((source / 'proof-source-lock.json').read_text())
    hashes = {x['module']: x['destination_sha256'] for x in lock['copies']}
    assert (source / 'LICENSE').read_bytes() == (ROOT / 'lean/LICENSE-TR06').read_bytes()
    yield 'local_file\tupstream_module\tupstream_sha256'
    for file in modules:
        dest = ROOT / 'lean' / 'TR05' / 'Upstream' / (file + '.lean')
        for module in re.findall(r'^-- (NLA\.[.a-zA-Z0-9_]+)$', dest.read_text(), re.M):
            path = source.joinpath(*module.split('.')).with_suffix('.lean')
            digest = hashlib.sha256(path.read_bytes()).hexdigest()
            if digest != hashes[module]:
                raise ValueError(f'Unexpected upstream bytes for {module}')
            yield f'{dest.name}\t{module}\t{digest}'


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('nla', type=Path, help='OpenProblemsInNLA at ' + PIN)
    parser.add_argument('--write', action='store_true', help='regenerate the source index')
    args = parser.parse_args()
    data = '\n'.join(source_index(args.nla)) + '\n'
    if args.write:
        INDEX.write_text(data)
    if data != INDEX.read_text():
        raise ValueError('Source index differs')
    print('Verified original inputs:', len(data.splitlines()) - 1)
