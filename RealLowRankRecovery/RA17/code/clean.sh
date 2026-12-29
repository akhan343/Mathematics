#!/bin/sh
# Reuse external dependencies only, without any of this project's oleans.
set -eu
cd "$(dirname "$0")/.."
cache=$(cd .lake/packages && pwd -P)
dest=$(mktemp -d "${TMPDIR:-/tmp}/ra17-standalone.XXXXXXXX")
echo "Fresh project in $dest"
cp -R RA17 RA17.lean Audit.lean Walk.lean Statements.lean lean-toolchain lakefile.toml lake-manifest.json "$dest/"
mkdir "$dest/code" "$dest/logs" "$dest/.lake"
cp code/audit_dependencies.py "$dest/code/"
ln -s "$cache" "$dest/.lake/packages"
cd "$dest"
lean --version
lake --version
python3 -B - <<'PY'
from pathlib import Path
import json, subprocess
for p in json.loads(Path('lake-manifest.json').read_text())['packages']:
    path = Path('.lake/packages') / p['name']
    def git(*args):
        return subprocess.check_output(['git','-C',str(path),*args], text=True).strip()
    head = git('rev-parse','HEAD')
    print(p['name'], head)
    if head != p['rev'] or git('status','--porcelain','--untracked-files=no'):
        raise ValueError('Unmatched pin or modified files: '+p['name'])
PY
test ! -e .lake/build
lake build
lake env lean Audit.lean
lake env lean Walk.lean
python3 -B code/audit_dependencies.py
lake env lean Statements.lean > logs/statements.log
echo "Clean build and dependency checks passed."
