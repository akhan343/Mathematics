#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/.."
export PYTHONDONTWRITEBYTECODE=1
python3 geometry/check_lift.py | diff -u geometry/lift.log -
python3 geometry/check_cyclic.py | diff -u geometry/cyclic.log -
python3 geometry/check_rounding.py | diff -u geometry/rounding.log -
python3 geometry/check_normal.py
python3 geometry/verify_marked.py
python3 geometry/find_marked.py | cmp geometry/marked.json -
bash geometry/replay.sh | diff -u geometry/replay.jsonl -
echo "All geometry checks passed."
