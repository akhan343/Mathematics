"""After lake build run with lake env python3 tools/kernel.py.

Replay each local module explicitly in Lean4Lean. For each invocation the
imported packages' oleans are assumed. Replaying local imports separately is
intentional. This is not a full rebuild of Lean, Mathlib or TauCeti.
"""
from pathlib import Path
from hashlib import sha256
import os
import subprocess
import re

root = Path(__file__).resolve().parents[1]
tool = Path(os.environ['TR05_LEAN4LEAN']).resolve(strict=True)
files = {'.'.join(p.relative_to(root/'lean').with_suffix('').parts):p
         for p in (root/'lean').rglob('*.lean')}
completed = set()
order = []
def add(name):
    if name in completed:
        return
    completed.add(name)
    for source in re.findall(r'^import (TR05(?:\.\w+)*)\s*$',files[name].read_text(),re.M):
        add(source)
    order.append(name)

add('TR05')
if set(files) != set(order):
    raise SystemExit('Unimported project source: '+str(set(files)-set(order)))
print('Checker executable SHA256', sha256(Path(tool).read_bytes()).hexdigest(),flush=True)
for module in order:
    path = files[module]
    print('Checking',module,sha256(path.read_bytes()).hexdigest(),flush=True)
# The upstream CLI accepts a *prefix*. Check that every requested module
# appeared in its verbose report before accepting the process exit status.
names = []
with subprocess.Popen([tool,'-v','TR05'], cwd=root, stdout=subprocess.PIPE,
                      stderr=subprocess.STDOUT, text=True,
                      env={**os.environ,'LEAN_NUM_THREADS':'1'}) as proc:
    for line in proc.stdout:
        print(line.rstrip(),flush=True)
        m = re.fullmatch(r'replaying (TR05[.\w]*)',line.strip())
        if m:
            names.append(m.group(1))
    if proc.wait():
        raise SystemExit('Lean4Lean replay failed')
if sorted(names) != sorted(order):
    raise SystemExit('unexpected module list: '+repr(names))
for module in order:
    print('Passed',module)
print('Finished checking',len(order),'modules.')
