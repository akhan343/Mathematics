#!/bin/sh
# Verification only. Run from the standalone project, without discovery.
set -eu
cd "$(dirname "$0")"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-1}"
mkdir -p build/recheck logs
out=build/recheck

compile_checkers() {
  if [ "${TR31_ARM_DOT:-0}" = 1 ]; then
    set -- -DTR31_ARM_DOT
  else
    set --
  fi
  "${CXX:-c++}" -std=c++17 -O3 "$@" code/verify.cpp -o "$out/verify"
  "${CXX:-c++}" -std=c++17 -O3 "$@" code/test_product.cpp -o "$out/products"
  "${CXX:-c++}" -std=c++17 -O3 code/orbit_verify.cpp -o "$out/orbit"
}

fast_checks() {
  "$out/products"
  python3 -c 'import sys; sys.exit(0 if __debug__ else "Enable Python assertions")'
  python3 code/symbolic.py --test
  python3 code/test_verify.py "$out/verify"
  python3 code/test_orbit_verify.py "$out/orbit"
  python3 code/test_binary.py
  python3 code/test_orbit_audit.py
  python3 code/test_audit_forest.py
  python3 code/graph_check.py
  python3 code/orbit/opening4_audit.py
  python3 code/audit_chain_transfer.py
  python3 code/audit_chain_trees.py
}

forest_checks() {
  python3 code/audit_chain.py
  python3 code/binary_check.py --pivots "$out/binary-pivots.jsonl" > "$out/binary.log"
  python3 code/audit_forest.py --pivots "$out/forest-pivots.jsonl"
  cmp certificates/forest-pivots.jsonl "$out/forest-pivots.jsonl"
  python3 code/orbit_audit.py --verify "$out/orbit" > "$out/orbit.log"
}

integer_checks() {
  "$out/verify" certificates/anchor/*.txt > "$out/anchor.log"
  "$out/verify" certificates/six-*.txt > "$out/six.log"
  python3 code/cell_batches.py 4 5 6 7 8 9 10 11 12 --verify "$out/verify" > "$out/cells.log"
  python3 code/inventory.py --verify "$out/verify" > "$out/cubic.log"
  python3 code/inventory.py --quartic --verify "$out/verify" > "$out/quartic.log"
  python3 code/finite.py --verify "$out/verify" > "$out/finite.log"
  python3 code/mixed.py --verify "$out/verify" > "$out/mixed.log"
  python3 code/integer_mixed.py --log "$out/mixed.log"
  python3 code/audit_mixed.py --log "$out/mixed.log"
  python3 code/quintic.py --verify "$out/verify" > "$out/trace.log"
  python3 code/quintic_schedule.py --verify "$out/verify" > "$out/signed.log"
  python3 code/integer_quintic.py --trace "$out/trace.log" --signed "$out/signed.log"
  python3 code/compare_replays.py --directory "$out"
}

lean_checks() {
  lake build
  lake env lean Audit.lean
  lake env lean Walk.lean
  lake env lean Statements.lean
  python3 code/audit_dependencies.py
}

paper() {
  for pass in 1 2 3; do
    pdflatex -halt-on-error -interaction=nonstopmode secants.tex > "$out/paper-$pass.log"
  done
  if grep -E 'undefined (references|citations)|Overfull|multiply defined' secants.log; then
    exit 1
  fi
}

case "${1:-fast}" in
  fast) compile_checkers; fast_checks ;;
  trees) compile_checkers; forest_checks ;;
  integer) compile_checkers; integer_checks ;;
  lean) lean_checks ;;
  paper) paper ;;
  all) lean_checks; compile_checkers; fast_checks; forest_checks; integer_checks; paper ;;
  *) echo "Use $0 [fast|trees|integer|lean|paper|all]" >&2; exit 2 ;;
esac
echo "Completed ${1:-fast} checks."
