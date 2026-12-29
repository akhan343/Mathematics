#!/bin/sh
# Run from a standalone checkout or its parent Mathematics workspace.
set -eu
cd "$(dirname "$0")"
PYTHON=${PYTHON:-python3}
export VECLIB_MAXIMUM_THREADS=1
export PYTHONDONTWRITEBYTECODE=1
mkdir -p build/check build/tex
case "${1:-all}" in
    all|lean|data|paper) ;;
    *) echo "usage: ./check.sh [all|lean|data|paper]" >&2; exit 2 ;;
esac
if [ "${1:-all}" = all ] || [ "${1:-all}" = lean ]; then
    lake build >build/check/build.txt 2>&1 || {
        tail -n 60 build/check/build.txt >&2
        exit 1
    }
    tail -n 1 build/check/build.txt
    lake env lean Audit.lean >build/check/axioms.txt 2>&1 || {
        cat build/check/axioms.txt >&2
        exit 1
    }
    "$PYTHON" - <<'PY'
from pathlib import Path
import re
s=Path("build/check/axioms.txt").read_text()
r=re.search(r"Checked (\d+) declarations in (\d+) project modules\.",s)
if not r or int(r[2]) != len(list(Path("lean").rglob("*.lean"))):
    raise SystemExit("Audit failed to cover every source module")
print(r[0])
PY
fi
if [ "${1:-all}" = all ] || [ "${1:-all}" = data ]; then
    "$PYTHON" -c 'import sys; sys.exit(0 if __debug__ else "Enable Python assertions")'
    "$PYTHON" code/verify.py >build/check/verify.txt
    "$PYTHON" code/formulas.py >build/check/formulas.txt
    "$PYTHON" code/search_a5.py --check certificates/eight.json >build/check/search_a5.txt
    "$PYTHON" code/search_digits.py --n 3 --bits 128 >build/check/search_digits.json
    "$PYTHON" code/search_hopf.py --scan --check certificates/hopf.json >build/check/search_hopf.txt
    "$PYTHON" code/signs.py >build/check/signs.txt
    "$PYTHON" code/ternary.py >build/check/ternary.txt
    "$PYTHON" code/search_rotation.py --check certificates/rotation.json >build/check/search_rotation.txt
    "$PYTHON" code/quintic.py >build/check/quintic.txt
    "$PYTHON" code/grid.py >build/check/grid.txt
    "$PYTHON" code/decode.py --seed 1148 --count 1500 >build/check/decode.txt
    cat build/check/verify.txt build/check/formulas.txt build/check/grid.txt build/check/decode.txt
fi
if [ "${1:-all}" = all ] || [ "${1:-all}" = paper ]; then
    latexmk -pdf -halt-on-error -interaction=nonstopmode -outdir=build/tex phase-retrieval.tex \
        >build/check/latexmk.txt 2>&1 || {
        tail -n 40 build/check/latexmk.txt >&2
        exit 1
    }
    cp build/tex/phase-retrieval.log build/check/latex.log
    if grep -E 'Overfull|undefined references|Citation .* undefined|Reference .* undefined' build/check/latex.log; then
        exit 1
    fi
    cp build/tex/phase-retrieval.pdf phase-retrieval.pdf
    grep "Output written on" build/check/latex.log
fi
