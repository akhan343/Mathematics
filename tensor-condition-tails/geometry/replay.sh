#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
for sides in "10000 10000 10000" "10000 10000 1000" "10000 10000 512" \
             "10000 20000 20000" "10000 20000 70001" "150000 150000 500" \
             "12345 15051 12347" "20000 25000 40000"; do
    read -r rows cols slots <<<"$sides"
    python3 make_plan.py "$rows" "$cols" "$slots" | python3 check_plan.py
done
python3 check_moves.py
