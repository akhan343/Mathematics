#!/bin/sh
# Run from the workspace root. Set SP03_DATA to a folder containing archived
# files, or an empty directory for the optional download and full root test.
set -eu
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-3}"
lake build SP03
lake env lean symplectic-ed/lean/Dependencies.lean
lake env lean symplectic-ed/code/CheckPacked.lean
lake env lean symplectic-ed/code/CheckSymPower.lean
lake env lean symplectic-ed/code/CheckSymAffine.lean
cd symplectic-ed
mkdir -p build
if [ -n "${SP03_DATA:-}" ]; then
    python3 code/check_equations.py
    python3 code/inputs.py "$SP03_DATA"
    python3 code/verify.py "$SP03_DATA"/rank[1234].npz > build/roots.txt
    cat build/roots.txt
    grep -q '^distinct simple 31183 ' build/roots.txt
    python3 code/extend.py "$SP03_DATA/rank4.npz" certificates/extra.npz > build/extra.txt
    cat build/extra.txt
    grep -q '^separated 31186 ' build/extra.txt
    python3 code/extend.py "$SP03_DATA/rank4.npz" certificates/expanded.npz > build/expanded.txt
    tail -1 build/expanded.txt
    grep -q '^separated 31275 ' build/expanded.txt
    python3 code/extend.py "$SP03_DATA/rank4.npz" certificates/returned.npz > build/returned.txt
    tail -1 build/returned.txt
    grep -q '^separated 31318 ' build/returned.txt
fi
python3 code/diag_pole.py
python3 code/diag_phase_border.py
python3 code/diag_phase_jet.py
python3 code/check_jet_angles.py
python3 code/check_diagonal96.py
python3 code/check_cone_ranks.py
python3 code/check_tape.py
python3 code/mixed.py --check
python3 code/matchings.py --check
python3 code/check_matchings.py
python3 code/triples.py
python3 code/dense_triples.py
python3 code/check_triples.py
python3 code/check_asymmetric.py
python3 code/triangle.py
python3 code/triangle_direction.py
python3 code/asym_lean.py
python3 code/mobile.py
python3 code/check_prime_one.py
python3 code/ternary.py --check
python3 code/macaulay.py --check
python3 code/check_macaulay.py
python3 code/systems.py
python3 code/windows.py
python3 code/scalar.py
python3 code/graph.py
python3 code/check_graph.py
python3 code/diagonal.py
python3 code/check_diagonal.py
python3 code/frames.py
python3 code/check_frames.py
python3 code/four_cells.py
python3 code/check_four_cells.py
python3 code/plane_seeds.py
python3 code/plane_lean.py
python3 code/check_planes.py
python3 code/check_trio.py
python3 code/sparse.py --write build/ideals --small
python3 code/check_sparse.py
python3 code/orbit.py --write build/ideals
python3 code/check_orbit.py build/ideals/orbit-[1234].json
python3 code/orbit.py --thin --write build/ideals 4
python3 code/check_orbit.py build/ideals/thin-4.json
python3 code/mark_lean.py
python3 code/mark_lean.py --symmetric
python3 code/symmetric_cut.py
python3 code/sym_hidden.py
# The full marked run uses CBLAS and several gigabytes of memory and temporary storage.
if [ "${SP03_SYMMETRIC_RANK:-0}" = 1 ]; then
    python3 code/sym_affine_rows.py
    python3 code/sym_affine_three.py
    # Reconstruct the quotient certificates in a shared scratch directory.
    # The C++ drivers change directory while running, so use an absolute path.
    work="$PWD/build/sym-affine"
    python3 code/sym_affine_next_full.py --compare
    python3 code/sym_affine_high_tables.py "$work"
    python3 code/sym_affine_high_four.py "$work"
    python3 code/sym_affine_high_five.py "$work"
    python3 code/sym_affine_high_solve.py "$work"
    python3 code/sym_affine_high_recycle.py "$work"
    python3 code/sym_affine_high_beta.py "$work"
    python3 code/sym_affine_next_beta.py "$work" --relations
    python3 code/sym_affine_high_actions.py "$work"
    python3 code/sym_affine_high_weights.py "$work"
    python3 code/sym_affine_next_pencil.py "$work" --compare
    python3 code/sym_boundary.py
    python3 code/sym_trace.py
    python3 code/sym_trace.py --alternate --save-tail build/sym-trace
    python3 code/sym_boundary_tail.py build/sym-trace
    python3 code/sym_boundary_words.py build/sym-trace
    python3 code/sym_boundary_cubic.py build/sym-trace
    python3 code/sym_block_cover.py
    python3 code/sym_grade_table.py
    python3 code/sym_block_match.py
    python3 code/sym_sparse.py
    python3 code/sym_position.py
    python3 code/sym_cubic.py
    python3 code/sym_trace.py --alternate --save-four build/sym-flag
    python3 code/sym_fourth.py --basis 4 2 --save build/sym-flag
    python3 code/sym_flag_solve.py build/sym-flag
    python3 code/sym_fourth_witness.py build/sym-flag
    python3 code/sym_power_trace.py
    python3 code/sym_flag_power.py build/sym-flag
    python3 code/sym_flag_rows.py build/sym-flag
    python3 code/sym_power.py build/sym-flag
    python3 code/sym_syz.py
    python3 code/sym_three.py
    python3 code/sym_place_rank.py
    python3 code/sym_place_three.py
fi
python3 code/projective_ceil.py
python3 code/affine_ceil.py
python3 code/affine_ceil_mirror.py
python3 code/affine_ceil_symmetric.py
python3 code/projective.py build/projective.json
cmp certificates/projective.json build/projective.json
python3 code/check_projective.py certificates/projective.json
python3 code/check_nine.py
python3 code/joint_bridge.py
python3 code/joint_affine.py
python3 code/check_joint_affine.py
python3 code/mirror_route.py
python3 code/mirror_route_affine.py
python3 code/mirror_route_check.py
python3 code/test_mirror_route.py
VECLIB_MAXIMUM_THREADS=1 OPENBLAS_NUM_THREADS=1 python3 code/check_diagonal_orbits.py
VECLIB_MAXIMUM_THREADS=1 OPENBLAS_NUM_THREADS=1 python3 code/check_diagonal_free.py
python3 code/orbit.py --ten --write build/ideals 4
python3 code/check_orbit.py build/ideals/ten-4.json
python3 code/filtered.py
python3 code/check_filtered.py
python3 code/odd.py
python3 code/odd_scores.py
python3 code/odd_pilot.py --limit 2
python3 code/odd_syzygy.py
python3 code/two.py
python3 code/check_two.py
python3 code/check_joint.py
python3 code/check_flags.py
python3 code/merges.py
python3 code/check_merges.py
python3 code/flow_check.py
python3 code/case_flow.py
python3 code/packed_limits.py
python3 code/check_ray.py
python3 code/general.py 1 2 3 >build/rational.txt
cat build/rational.txt
grep -q '^degree 3 544$' build/rational.txt
python3 code/degree.py >build/degree.txt
cat build/degree.txt
grep -Fq 'degrees [4, 24, 544, 31392]' build/degree.txt
sh code/recheck.sh >build/direct.txt
cat build/direct.txt
diff -u certificates/direct.expected build/direct.txt
latexmk -pdf -interaction=nonstopmode -halt-on-error -outdir=build symplectic.tex
if grep -E 'Overfull|undefined references|undefined citations|multiply defined|multiply-defined' build/symplectic.log; then
    exit 1
fi
