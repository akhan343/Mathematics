"""Run from the standalone repository after fetching locked dependencies."""
import json, subprocess, pathlib
def read(*args):
    return subprocess.check_output(args, text=True).strip()
for tool in ('lean', 'lake'):
    print(read(tool, '--version'))
manifest = json.loads(pathlib.Path('lake-manifest.json').read_text())
for pkg in manifest['packages']:
    folder = manifest['packagesDir']+'/'+pkg['name']
    rev = read('git','-C',folder,'rev-parse','HEAD')
    changes = read('git','-C',folder,'status','--porcelain','--untracked-files=no')
    print(pkg['name'],rev, changes or 'tracked files clean')
    if rev != pkg['rev'] or changes:
        raise SystemExit('Dependency mismatch')
