#!/bin/sh
# This script regenerates proof inputs. Use a disposable copy of the source tree.
set -eu
cd "$(dirname "$0")"
export PYTHONHASHSEED=0
mkdir -p build certificates/graphs certificates/anchor certificates/orbits
compile() {
  "${CXX:-c++}" -std=c++17 -O3 -Icode "$1" -o "build/$2"
}
standard() {
  compile code/discover.cpp discover
  python3 code/cases.py
  python3 code/quartic.py
  python3 code/finite.py
  python3 code/small.py
  python3 code/six.py --discover
  python3 code/transfer.py
  compile code/anchor.cpp anchor
  build/anchor
  python3 code/words.py --anchor
  python3 code/anchor_link.py
}
graphs() {
  compile code/graph_search/p3m.cpp p3m
  mkdir -p build/graph-five build/graph-one
  (
    cd build/graph-five
    python3 ../../code/graph_search/five/ray.py 4 5 6 7 8
    python3 ../../code/graph_search/five/compact.py 4 5 6 7 8
    cp jobs*.txt data*.json ../../certificates/graphs/
  )
  (
    cd build/graph-one
    python3 ../../code/graph_search/one/ray.py 4 5 6 7
    python3 ../../code/graph_search/one/compact.py 4 5 6 7
    for k in 4 5 6 7; do
      cp "jobs$k.txt" "../../certificates/graphs/jobs$((k+5)).txt"
      cp "data$k.json" "../../certificates/graphs/data$((k+5)).json"
    done
  )
  python3 code/graph_check.py
}
cells() {
  compile code/cubic_cells.cpp cubic-cells
  python3 code/cell_batches.py 4 5 6 7 8 9 10 11 12 --discover --emit
  python3 code/curves.py 4 5 6 7 8 9 10 11 12
}
mixed() {
  compile code/mixed.cpp mixed
  compile code/quintic.cpp quintic-search
  python3 code/mixed.py --discover build/mixed
  python3 code/quintic.py --discover build/quintic-search
  python3 code/quintic_schedule.py --discover build/quintic-search
}
orbits() {
  compile code/orbit/discover.cpp orbit-discover
  python3 code/orbit/make.py
  python3 code/orbit/leaves.py build/orbit-discover
}
trees() {
  python3 code/chains.py
  python3 code/binary_orbit.py
  python3 code/direct_binary.py
  python3 code/orbit/layered.py
  python3 code/orbit/high.py
  python3 code/orbit/compact.py
  python3 code/orbit/middle4.py
  python3 code/orbit/small4.py
  python3 code/orbit/trail.py
  python3 code/orbit/join4.py
  python3 code/orbit/middle5.py
  python3 code/orbit/opening4.py
  python3 code/orbit/bridge4.py
  python3 code/audit_forest.py --pivots certificates/forest-pivots.jsonl
}
case "${1:-}" in
  standard) standard ;;
  graphs) graphs ;;
  cells) cells ;;
  mixed) mixed ;;
  orbits) orbits ;;
  trees) trees ;;
  all) standard; graphs; cells; mixed; orbits; trees ;;
  *) echo "In a disposable copy use $0 [standard|graphs|cells|mixed|orbits|trees|all]" >&2; exit 2 ;;
esac
