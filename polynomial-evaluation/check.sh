#!/bin/sh
# Check the published inputs without rewriting the saved logs.
set -eu
base=$(CDPATH='' cd -- "$(dirname -- "$0")" && pwd)
if [ -f "$base/lakefile.toml" ]; then
    cd "$base"
else
    cd "$base/.."
fi
lake build MF25
lake env lean "$base/lean/AuditMF25.lean"
lake env lean "$base/lean/MF25.lean"
lake env lean "$base/lean/Statements.lean"
python3 -I "$base/code/five.py"
python3 -I "$base/code/pivots.py"
python3 -I "$base/code/verify.py"
python3 -B "$base/code/crosscheck.py"
