"""Record all pinned Lake dependencies and optionally verify local HEADs."""
from pathlib import Path
import json
import subprocess
import sys

root = Path(__file__).resolve().parents[1]
packages = json.loads((root/'lake-manifest.json').read_text())['packages']
print('package\tcommit\trepository')
for p in packages:
    revision = p['rev']
    if len(revision) != 40 or p['type'] != 'git':
        raise SystemExit('Unpinned '+p['name'])
    if '--check' in sys.argv:
        base = root/'.lake'/'packages'/p['name']
        actual = subprocess.check_output(['git','-C',str(base),'rev-parse','HEAD'],text=True).strip()
        if actual != revision:
            raise SystemExit('Revision mismatch for '+p['name'])
        dirty = subprocess.check_output(['git','-C',str(base),'status','--porcelain','-uno'],text=True)
        if dirty:
            raise SystemExit('Tracked changes in '+p['name']+'\n'+dirty)
    print(p['name'],revision,p['url'],sep='\t')
