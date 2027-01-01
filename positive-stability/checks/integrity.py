"""Check review and packaging hashes and align transcripts with sources."""
from pathlib import Path
from hashlib import sha256
import re, subprocess, sys
src = sorted(Path('lean').rglob('*.lean'))
expected = dict((x[1],x[0]) for x in re.findall(
    r'^([0-9a-f]{64})  (lean/[^ ]+\.lean)$',
    Path('reviews/semantic.md').read_text(),re.M))
actual = {str(p):sha256(p.read_bytes()).hexdigest() for p in src}
if expected != actual:
    raise ValueError('Source list or hash differs from the review and packaging manifests')
print(len(actual),'source checksums agree')
for f in src+[Path('Direct.lean'),Path('Audit.lean')]:
    if re.search(r'\b(sorry|admit|native_decide|axiom)\b',f.read_text()):
        raise ValueError('Inspect proof source '+str(f))
print('No proof placeholders, native_decide or axiom declarations')
for name,command in [('arcs','checks/arcs.py'),('literature','check_literature.py'),
                     ('exact','checks/exact.py'),('replay','checks/replay.py'),
                     ('twodelete-exact','checks/twodelete.py')]:
    raw=subprocess.check_output([sys.executable,command])
    if raw!=Path('logs',name+'.txt').read_bytes():
        raise ValueError('Output changed in '+command)
    print(command,'matches recorded transcript')
