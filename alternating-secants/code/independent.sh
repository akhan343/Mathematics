#!/bin/sh
# Check selected proof terms and their dependencies with the Nanoda kernel.
set -eu
cd "$(dirname "$0")/.."
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-1}"
mkdir -p build/recheck
prefix="$(lean --print-prefix)"
group=${1:-geometry}
case "$group" in
geometry)
  set -- TR31.Propagation TR31.GeometryChart -- \
    TR31.secant_eq_closure TR31.secantDim_eq_trdeg TR31.secantDim_eq_secRank \
    TR31.secantDim_isGreatest TR31.secantDim_of_critical TR31.secRank_concave \
    TR31.zariskiTangent_wedge TR31.zariskiTangent_wedge_finrank
  ;;
rules)
  set -- TR31.BinarySound TR31.Word TR31.ForestRules TR31.Forest TR31.FirstMinor -- \
    TR31.Binary.sound TR31.Word.word_sound TR31.Forest.rules TR31.Forest.extra \
    TR31.Forest.prove TR31.Integral.preserved TR31.Integral.existsUnique_first
  ;;
assembly)
  set -- TR31.Assembly TR31.ChainLarge -- TR31.Pieces.all TR31.four_dimensions \
    TR31.Large.of_ratio TR31.Large.of_cutoff TR31.Large.from_seventeen \
    TR31.Large.four TR31.Large.five
  ;;
*) echo "Use $0 [geometry|rules|assembly]" >&2; exit 2 ;;
esac
file="build/recheck/export-$group.jsonl"
echo "Lean export $*"
lake env "$prefix/bin/leanexport" "$@" >"$file"
wc -cl "$file"
python3 code/verify_export.py "$file" "$@"
"$prefix/bin/nanoda_bin" code/nanoda.json <"$file"
