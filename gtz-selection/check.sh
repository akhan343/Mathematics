#!/bin/sh
# Run from any directory inside the repository or the standalone archive.
set -eu
cd "$(dirname "$0")/.."
case "${1:-all}" in
  all|lean|exact|sphere|paper) ;;
  *) echo 'Use check.sh [all|lean|exact|sphere|paper]' >&2; exit 2 ;;
esac
case "${1:-all}" in
  all|lean)
    lake build RA18
    lake env lean gtz-selection/lean/Check.lean
    lake env lean gtz-selection/lean/RA18.lean
    LEAN_NUM_THREADS=1 lake env leanchecker --verbose RA18
    ;;
esac
cd gtz-selection
case "${1:-all}" in
  all|exact)
    python3 -IB experiments/make.py --check
    python3 -IB experiments/verify.py
    python3 -B experiments/audit.py
    python3 -B experiments/pair.py
    python3 -B experiments/rounded.py
    python3 -IB experiments/ternary.py --check
    python3 -B experiments/ternary_check.py
    python3 -IB experiments/critical_coherence.py
    python3 -IB experiments/critical_generate.py --check
    python3 -IB experiments/price.py
    python3 -IB experiments/adaptive_check.py
    python3 -IB experiments/bernstein.py
    python3 -IB experiments/fourth.py
    python3 -IB experiments/fourth.py --relaxed
    python3 -IB experiments/fourth.py --quadratic
    python3 -IB experiments/fourth.py --shifted
    python3 -IB experiments/interval_check.py
    python3 -IB experiments/volume_audit.py
    python3 -IB experiments/long_audit.py
    python3 -IB experiments/spin_flags.py
    python3 -IB experiments/spin.py
    python3 -IB experiments/spin_quartic.py
    python3 -IB experiments/spin_blend.py
    python3 -IB experiments/spin_six.py --search
    python3 -IB experiments/spin_audit.py
    python3 -IB experiments/spin_sharp.py
    python3 -IB experiments/spin_sharp_audit.py
    python3 -IB experiments/spin_wave.py --search
    python3 -IB experiments/spin_wave_audit.py
    python3 -IB experiments/flag_table.py
    python3 -IB experiments/descent_check.py
    python3 -IB experiments/signcontact.py
    python3 -IB experiments/signs_check.py
    python3 -IB experiments/compress_check.py
    python3 -IB experiments/block2_bounds.py
    python3 -IB experiments/recursive2_check.py
    python3 -IB experiments/recursive2_audit.py
    python3 -IB experiments/saddle.py
    python3 -IB experiments/series_make.py --check
    python3 -IB experiments/series_check.py
    python3 -IB experiments/balance.py
    python3 -IB experiments/opposite.py
    python3 -IB experiments/seven.py
    python3 -IB experiments/seven_audit.py --short
    python3 -IB experiments/seven_recheck.py
    python3 -IB experiments/fiber.py
    python3 -IB experiments/seven_two.py --sample
    python3 -IB experiments/shell.py
    python3 -IB experiments/dualstress_find.py
    python3 -IB experiments/dualstress_projective.py
    python3 -IB experiments/dualstress_neighbors.py
    python3 -IB experiments/dualstress_simple.py
    python3 -IB experiments/dualstress_flat.py
    python3 -IB experiments/dualstress_ranks.py
    python3 -IB experiments/dualstress_transverse.py
    python3 -IB experiments/plucker2pentad.py
    python3 -IB experiments/plucker2rankone.py
    python3 -IB experiments/plucker2proof.py
    python3 -IB experiments/dualstress_audit.py
    python3 -IB experiments/plucker2check.py -j "${JOBS:-2}"
    python3 -IB experiments/plucker2eleven_check.py
    python3 -IB experiments/plucker2matched.py
    python3 -IB experiments/plucker2ten.py -j "${JOBS:-2}"
    python3 -IB experiments/plucker2tenextra.py -j "${JOBS:-2}"
    python3 -IB experiments/plucker2tenlast.py -j "${JOBS:-2}"
    python3 -IB experiments/plucker2tenlast_audit.py
    python3 -IB experiments/seven_dixon.py
    python3 -IB experiments/aspect_audit.py
    python3 -IB experiments/flat_transfer.py
    python3 -IB experiments/half_test.py
    python3 -IB experiments/symmetric_blocks.py
    python3 -IB experiments/chain_budget.py
    python3 -IB experiments/symmetric_inertia.py
    python3 -IB experiments/exchange_exact.py
    ;;
esac
case "${1:-all}" in
  all|sphere)
    python3 -IB experiments/sphere/both.py --jobs "${JOBS:-2}"
    python3 -IB experiments/sphere/attacks.py
    ;;
esac
case "${1:-all}" in
  all|paper)
    mkdir -p .build
    latexmk -pdf -interaction=nonstopmode -halt-on-error -outdir=.build decision.tex gtz.tex
    if grep -E 'undefined references|Citation .* undefined|Overfull|LaTeX Error' .build/gtz.log .build/decision.log
    then
      echo 'Review the LaTeX log.' >&2
      exit 1
    fi
    cp .build/gtz.pdf .build/decision.pdf .
    ;;
esac
