#!/bin/sh
set -eu
here=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
cd "$here/.."
if [ ! -f lakefile.toml ]; then cd ..; fi
lake build MF25
lake env lean "$here/../lean/AuditMF25.lean"
lake env lean "$here/../lean/MF25.lean"
lake env lean "$here/Statements.lean"
cd "$here"
python3 -B code/screen43.py
python3 -B code/bounds.py
python3 -B code/verify42.py certificates/exact42.json
python3 -B code/regverify.py certificates/reg-*.json
python3 -B code/polyverify.py certificates/axes44.json
python3 -B code/crosscheck.py
