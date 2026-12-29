#!/bin/sh
# Export proof terms and their transitive dependencies. Adapted from TR-31.
set -eu
cd "$(dirname "$0")/.."
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-1}"
mkdir -p build/recheck
prefix="$(lean --print-prefix)"
group=${1:-formula}
case "$group" in
formula)
  set -- RA17.Graph -- RA17.Graph.two_adic_formula RA17.Graph.answer_eq_mu \
    RA17.Graph.strict_iff RA17.Graph.integer_pos RA17.count_eq_mu RA17.improves_iff \
    RA17.optimal_nonempty RA17.optimal_sound RA17.no_smaller RA17.obstruction_iff \
    RA17.mu_eq_sq_sub_M RA17.mu_full RA17.mu_corank_one RA17.lower RA17.mu_le_complex \
    RA17.uniform_iff RA17.minorPower_pencil RA17.Diagonal.tests_uniform
  ;;
main)
  set -- RA17.Trace -- RA17.trace_classification RA17.Graph.integer_sound RA17.Graph.width_eq RA17.classification RA17.iff_enough RA17.strict_gain \
    RA17.evaluate_spec RA17.Pencils.rational_iff RA17.Pencils.grid_pencil
  ;;
examples)
  set -- RA17.Four RA17.Clifford RA17.Six -- RA17.Four.sos RA17.Four.tests_uniform \
    RA17.Four.mu_le_sub_five RA17.Four.M_le_M_add RA17.Clifford.family_uniform \
    RA17.Clifford.family_signed RA17.Clifford.nearby_le_M RA17.Six.uniform_nineteen \
    RA17.Six.min_rank RA17.Six.dim_range
  ;;
propagation)
  set -- RA17.Six.Reflection RA17.Four.Margin RA17.Clifford.Minors -- \
    RA17.Reflection.reflected_pencil RA17.Reflection.reflection RA17.Reflection.eventual_symmetry \
    RA17.Reflection.mu_plus_six RA17.Reflection.mu_minus_six RA17.Minors.multiplicity \
    RA17.Minors.radial RA17.Minors.rational_margin RA17.Minors.pencil \
    RA17.Four.Margin.criterion RA17.Four.Margin.rational
  ;;
bands)
  set -- RA17.Bands -- RA17.Bands.rank_one_gain RA17.Bands.mu_seven RA17.Bands.mu_ten \
    RA17.Bands.avoidance RA17.Bands.generic RA17.Bands.generators RA17.Bands.lower_count \
    RA17.Bands.chart RA17.Bands.chains RA17.Bands.ap RA17.Bands.realize \
    RA17.Bands.extremes RA17.Bands.rescale
  ;;
seven)
  set -- RA17.Seven -- RA17.Seven.mu_seven_two RA17.Seven.avoidance RA17.Seven.symmetric \
    RA17.Seven.projection RA17.Seven.moments_zero RA17.Seven.orbit RA17.Seven.table \
    RA17.Seven.contradiction_count RA17.Seven.rescale RA17.Seven.realize RA17.Seven.generic
  ;;
corank)
  set -- RA17.C3 -- RA17.C3.corank_three_gain RA17.C3.ten_dimensions RA17.C3.nine \
    RA17.C3.gain_of_criterion RA17.C3.avoidance RA17.C3.table RA17.C3.mixed RA17.C3.parity \
    RA17.C3.four RA17.C3.two_four RA17.C3.projection RA17.C3.total_need RA17.C3.realize \
    RA17.attained_iff_le_M RA17.seven_rank_three RA17.seven_rank_five RA17.ten_rank_three
  ;;
*) echo "Unknown group" >&2; exit 2 ;;
esac
file="build/recheck/export-$group.jsonl"
echo "Lean export $*"
lake env "$prefix/bin/leanexport" "$@" >"$file"
wc -cl "$file"
python3 code/verify_export.py "$file" "$@"
"$prefix/bin/nanoda_bin" code/nanoda.json <"$file"
