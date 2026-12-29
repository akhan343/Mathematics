#!/bin/sh
set -eu
cd "$(dirname "$0")"
work=$(mktemp -d)
trap 'rm -f "$work"/eliminate.so "$work"/replay.so "$work"/certificates.jsonl "$work"/residues.tsv "$work"/symbolic.log "$work"/interval.log "$work"/numerics.tsv "$work"/regress.log "$work"/classify.log "$work"/classification.tsv; rmdir "$work"' EXIT
CC=${CC:-cc}
PYTHON=${PYTHON:-python3}
case ${1:-verify} in
  discover)
    "$CC" -std=c11 -Wall -Wextra -O3 -shared -fPIC eliminate.c -o "$work/eliminate.so"
    "$PYTHON" -B discover.py "$work/eliminate.so" --output "$work/certificates.jsonl"
    cmp certificates.jsonl "$work/certificates.jsonl"
    ;;
  verify)
    "$CC" -std=c11 -Wall -Wextra -O3 -shared -fPIC replay.c -o "$work/replay.so"
    "$PYTHON" -B replay.py "$work/replay.so" --table "$work/residues.tsv"
    cmp residues.tsv "$work/residues.tsv"
    "$PYTHON" -B regress.py "$work/replay.so" > "$work/regress.log"
    cmp regress.log "$work/regress.log"
    "$PYTHON" -B interval.py > "$work/interval.log"
    cmp interval.log "$work/interval.log"
    ;;
  probes)
    "$PYTHON" -B classify.py --table "$work/classification.tsv" > "$work/classify.log"
    cmp classify.log "$work/classify.log"
    cmp classification.tsv "$work/classification.tsv"
    "$PYTHON" -B symbolic.py > "$work/symbolic.log"
    cmp symbolic.log "$work/symbolic.log"
    "$PYTHON" -B numerics.py > "$work/numerics.tsv"
    cmp numerics.tsv "$work/numerics.tsv"
    ;;
  *) echo 'Usage: sh run.sh [verify|discover|probes]' >&2; exit 2 ;;
esac
echo "OK ${1:-verify}"
