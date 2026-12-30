#!/bin/sh
# Run from any directory, with an environment from experiments/requirements.txt.
set -eu
cd "$(dirname "$0")/.."
PYTHON=${PYTHON:-python3}
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
export PYTHONDONTWRITEBYTECODE=1
out=$(mktemp -d "${TMPDIR:-/tmp}/ke01-replay.XXXXXXXX")
echo "Writing replay results to $out"
"$PYTHON" -c 'assert __debug__; import sys; sys.exit(0 if __debug__ else 1)'
(
  cd cubic_checks
  "$PYTHON" verify.py
  "$PYTHON" solver.py cases.json > "$out/cubic.json"
  cmp results.json "$out/cubic.json"
  "$PYTHON" horizon.py > "$out/horizon.json"
  cmp horizon.json "$out/horizon.json"
)
(
  cd experiments
  if command -v sha256sum >/dev/null; then
    sha256sum -c data/SHA256SUMS
  else
    shasum -a 256 -c data/SHA256SUMS
  fi
  "$PYTHON" verify.py
  "$PYTHON" exact.py --out "$out/experiments"
  "$PYTHON" run.py --inputs data/inputs.npz --out "$out/experiments"
  "$PYTHON" stack_test.py --out "$out/experiments"
  "$PYTHON" verify.py --out "$out/experiments"
)
(
  cd chain_checks
  "$PYTHON" verify_results.py
  "$PYTHON" rational_chain.py
  "$PYTHON" check.py --out "$out/chain"
  "$PYTHON" verify_results.py --out "$out/chain"
)
(
  cd filtered_checks
  "$PYTHON" verify.py
  "$PYTHON" run.py --out "$out/filtered"
  "$PYTHON" verify.py --out "$out/filtered"
  for f in terminal.json census.json wedges.json refinement.json binary64.csv
  do
    cmp "results/$f" "$out/filtered/$f"
  done
)
(
  cd packed_checks
  "$PYTHON" verify.py --check results.json
  "$PYTHON" check_variant.py --check variant_results.json
  "$PYTHON" check_adaptive.py --check adaptive_results.json
)
echo "All numerical and rational checkers passed."
