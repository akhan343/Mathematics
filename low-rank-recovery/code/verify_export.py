"""Confirm the requested theorem names occur as proofs in a Lean JSONL export.

The checker of the actual terms is Nanoda. This independent bookkeeping
test catches e.g. an empty export or omission of an intended declaration.
"""
from pathlib import Path
import hashlib
import json
import sys


def audit(file, goals):
    found = set()
    names = {0: ''}
    wanted = set(goals)
    if not wanted:
        raise ValueError('no target declarations')
    sha = hashlib.sha256()
    with Path(file).open('rb') as stream:
        for line in stream:
            sha.update(line)
            if line.startswith(b'{"in":'):
                item = json.loads(line)
                if 'str' in item:
                    n = item['str']
                    if n['pre'] in names:
                        name = names[n['pre']] + n['str']
                        if any(x == name or x.startswith(name+'.') for x in goals):
                            names[item['in']] = name+'.'
            elif line.startswith(b'{"thm":'):
                t = json.loads(line)['thm']
                target = names.get(t['name'], '')[:-1]
                if target in wanted:
                    if target in found or not all(isinstance(t.get(k), int) for k in ('type','value')):
                        raise ValueError(target)
                    found.add(target)
                    print('Theorem', target, 'type', t['type'], 'proof', t['value'])
    if found != wanted:
        raise ValueError('missing exported statements ' + str(wanted-found))
    print('Export SHA-256', sha.hexdigest())


if __name__ == '__main__':
    audit(sys.argv[1], sys.argv[sys.argv.index('--')+1:])
