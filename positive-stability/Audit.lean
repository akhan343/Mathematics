import MF31

#print MF31.Conjecture
#print axioms MF31.stability_four
#print axioms MF31.stability_through_four
#print axioms MF31.stable_iff_delete
#print axioms MF31.stable_iff_mix
#print axioms MF31.stable_iff_delete_local
#print axioms MF31.stable_stair_aux
#print axioms MF31.stable_stair
#print axioms MF31.stable_hessenberg
#print axioms MF31.sector_single
#print axioms MF31.sector_double
#print axioms MF31.stability_rank_two
#print axioms MF31.Arc.cut_bound
#print axioms MF31.Sharp.sharp_P
#print axioms MF31.Sharp.sharp_P2
#print axioms MF31.d_small
#print axioms MF31.Examples.failure_D
#print axioms MF31.Examples.scaled_negative
#print axioms MF31.Examples.two_delete
#print axioms MF31.Examples.block_negative
#print axioms MF31.stability_through_six
#print axioms MF31.stability_five
#print axioms MF31.stability_six
#print axioms MF31.five_by_cubic
#print axioms MF31.stability_seven_of_delete
#print axioms MF31.Angular.matrix_Q_count
#print axioms MF31.Angular.matrix_count
#print axioms MF31.stable_of_few
#print axioms MF31.Angular.seven
#print axioms MF31.Examples.combined_row_failure
#print axioms MF31.Examples.TwoRows.mixed_failure
#print axioms MF31.Examples.Increasing.increasing_failure
#print axioms MF31.Examples.Increasing.decreasing_failure
#print axioms MF31.count_row
#print axioms MF31.stable_iff_row
#print axioms MF31.stable_iff_scale_row
#print axioms MF31.count_delete
#print axioms MF31.count_mix
#print axioms MF31.count_derivative
#print axioms MF31.Five.dichotomyQ
#print axioms MF31.stability_rank_three
#print axioms MF31.Examples.failure_transform
#print axioms MF31.Cube.four_dvd_badCount
#print axioms MF31.Cube.four_dvd_count
#print axioms MF31.Angular.Sharp.family
#print axioms MF31.Cube.witness_of_block
#print axioms MF31.Cube.no_witness
#print axioms MF31.Median.cone_ne_zero
#print axioms MF31.Five.block_form
#print axioms MF31.Five.stable_iff_ratio
#print axioms MF31.Five.dichotomy
#print axioms MF31.Circ.stable_circulant_five
#print axioms MF31.Examples.failure_shift
#print axioms MF31.Examples.failure_mixed
#print axioms MF31.obstruction
#print axioms MF31.seven_constraints
#print axioms MF31.blend_cube_injective
#print axioms MF31.cubic_rigidity
#print axioms MF31.cubic_rigidity_sq
#print axioms MF31.cubic_sector
#print axioms MF31.stable_cubic
#print axioms MF31.cube_rigidity
#print axioms MF31.opposed_cube
#print axioms MF31.IsP2.of_intertwining
#print axioms MF31.Symmetry.block_isP2
#print axioms MF31.Symmetry.stable_iff
#print axioms MF31.minimal_involution
#print axioms MF31.minimal_odd_permutations
#print axioms MF31.stability_involution
#print axioms MF31.stability_centrosymmetric
#print axioms MF31.stability_circulant_even
#print axioms MF31.Symmetry.Family.block_isP2
#print axioms MF31.stability_commuting_involutions
#print axioms MF31.cyclic_model
#print axioms MF31.no_invariant_map
#print axioms MF31.ComplexQ.counterexample
#print axioms MF31.ComplexQ.no_similarity
#print axioms MF31.seven_repeated
#print axioms MF31.no_five_rows
#print axioms MF31.SevenGraph.impossible
#print axioms MF31.IsP2.inv
#print axioms MF31.Conditional.stable_iff_rowPoly
#print axioms MF31.Conditional.through_lt
#print axioms MF31.Conditional.diagonal_lt_six
#print axioms MF31.Conditional.trace_lt
#print axioms MF31.Conditional.odd_sum_lt
#print axioms MF31.Conditional.even_sum_lt
#print axioms MF31.Conditional.rank_one_count
#print axioms MF31.median_path
#print axioms MF31.Principal.bound
#print axioms MF31.Principal.triangle
#print axioms MF31.Principal.square
#print axioms MF31.Principal.cycle
#print axioms MF31.SevenGraph.balance
#print axioms MF31.SevenGraph.cover
#print axioms MF31.Conditional.through_all_lt
#print axioms MF31.Conditional.dual_sum_lt
#print axioms MF31.Conditional.seven_of_bounds
#print axioms MF31.Conditional.seven_iff
#print axioms MF31.Conditional.phase_cross
#print axioms MF31.Conditional.seven_ratio
#print axioms MF31.Conditional.seven_trace_gap
#print axioms MF31.Conditional.seven_trace
#print axioms MF31.Conditional.seven_hurwitz
#print axioms MF31.seven_all_repeated
#print axioms MF31.SevenGraph.inverse_obstruction
#print axioms MF31.stable_seven_cubic
#print axioms MF31.Cube.four_dvd_badCount_correction
#print axioms MF31.Conditional.Octave.impossible
open Lean

run_cmd do
  let env ← getEnv
  let mut modules : Nat := 0
  let mut declarations : Nat := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`MF31).isPrefixOf mod then
      modules := modules + 1
      for name in data.constNames do
        declarations := declarations + 1
        let axs ← collectAxioms name
        unless axs.all (fun a => #[`Classical.choice, `propext, `Quot.sound].contains a) do
          throwError "Unexpected axioms in {mod}, {name}: {axs}"
  logInfo m!"Checked {declarations} declarations in {modules} project modules."
