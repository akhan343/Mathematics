#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
mkdir -p logs
lake build > logs/build.log 2>&1
tail -1 logs/build.log
python3 -B code/statements.py
lake env lean Audit.lean > logs/audit.log 2>&1
lake env lean Walk.lean > logs/walk.log 2>&1
python3 -B code/audit_dependencies.py >> logs/walk.log
cat logs/audit.log logs/walk.log
lake env lean Statements.lean > logs/statements.log 2>&1
LEAN_NUM_THREADS=1 lake env leanchecker -v RA17 > logs/leanchecker.log 2>&1
tail -4 logs/leanchecker.log
