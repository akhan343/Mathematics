import TR05

/-! Run with lake env lean Audit.lean after lake build.
This checks the transitive axioms of every local declaration and reports
the exported theorem statements, including all implicit arguments. -/
open Lean

set_option maxHeartbeats 8000000 in
run_cmd do
  let env ← getEnv
  let mut modules : Nat := 0
  let mut declarations : Nat := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`TR05).isPrefixOf mod then
      modules := modules + 1
      for name in data.constNames do
        declarations := declarations + 1
        let axs ← collectAxioms name
        unless axs.all (fun a => #[`Classical.choice, `propext, `Quot.sound].contains a) do
          throwError "Unexpected axioms in {mod}, {name}: {axs}"
      logInfo m!"{mod} checked {data.constNames.size} declarations"
  logInfo m!"Passed. Checked {declarations} declarations in {modules} project modules."

#print NLA.Statements.TR06.GenericComplexIdentifiable
#print NLA.Statements.TR06.UniqueSummands
#print NLA.Statements.TR06.RegularDecomposition
#print NLA.Statements.TR06.SmoothIdentifiable
#print NLA.Statements.TR06.ManifoldDimension
#print NLA.Statements.TR06.InducedVolume
#print NLA.Statements.TR06.GaussianWeight
#print NLA.Statements.TR06.Normalizer
#print TR05.law
#print TR05.condition
#print TR05.InfiniteMean
#print TR05.Target
#print TR05.PoleAt
#print TR05.PoleChart
#print TR05.ThickTail
#print TR05.LowerBounds
#print TR05.Cubic.Data
#print TR05.terracini
#print TR05.Cubic.Data.chart

-- Public proof obligations and transitive axioms
#check @TR05.binaryFour
#print axioms TR05.binaryFour
#check @TR05.binaryThree
#print axioms TR05.binaryThree
#check @TR05.normalizer_bounds
#print axioms TR05.normalizer_bounds
#check @TR05.pack_norm_perm
#print axioms TR05.pack_norm_perm
#check @TR05.condition_ge
#print axioms TR05.condition_ge
#check @TR05.pack_derivative
#print axioms TR05.pack_derivative
#check @TR05.condition_eq_branch_norm
#print axioms TR05.condition_eq_branch_norm
#check @TR05.Cube.pivot
#print axioms TR05.Cube.pivot
#check @TR05.Cube.sum_chart
#print axioms TR05.Cube.sum_chart
#check @TR05.Cube.differentiable_factors
#print axioms TR05.Cube.differentiable_factors
#check @TR05.Cube.lifts
#print axioms TR05.Cube.lifts
#check @TR05.Cube.smooth
#print axioms TR05.Cube.smooth
#check @TR05.Cube.deriv_entry
#print axioms TR05.Cube.deriv_entry
#check @TR05.Cube.injective
#print axioms TR05.Cube.injective
#check @TR05.Cube.poleChart
#print axioms TR05.Cube.poleChart
#check @TR05.Cube.unique
#print axioms TR05.Cube.unique
#check @TR05.Cube.eval_openPolynomial
#print axioms TR05.Cube.eval_openPolynomial
#check @TR05.Cube.generic
#print axioms TR05.Cube.generic
#check @TR05.cube_infiniteMean
#print axioms TR05.cube_infiniteMean
#check @TR05.cube_thickTail
#print axioms TR05.cube_thickTail
#check @TR05.cube_infiniteMean_unconditional
#print axioms TR05.cube_infiniteMean_unconditional
#check @TR05.Cubic.parity_eval
#print axioms TR05.Cubic.parity_eval
#check @TR05.Cubic.parity_smooth
#print axioms TR05.Cubic.parity_smooth
#check @TR05.Cubic.coeff_eval
#print axioms TR05.Cubic.coeff_eval
#check @TR05.Cubic.Data.smooth
#print axioms TR05.Cubic.Data.smooth
#check @TR05.Cubic.Data.moving_apply
#print axioms TR05.Cubic.Data.moving_apply
#check @TR05.Cubic.Data.pivot
#print axioms TR05.Cubic.Data.pivot
#check @TR05.Cubic.Data.moving_diff
#print axioms TR05.Cubic.Data.moving_diff
#check @TR05.Cubic.Data.sum_lift
#print axioms TR05.Cubic.Data.sum_lift
#check @TR05.Cubic.Data.pole
#print axioms TR05.Cubic.Data.pole
#check @TR05.Cubic.Data.poleChart
#print axioms TR05.Cubic.Data.poleChart
#check @TR05.defect
#print axioms TR05.defect
#check @TR05.packing_lowerBounds
#print axioms TR05.packing_lowerBounds
#check @TR05.diagonal_lowerBounds
#print axioms TR05.diagonal_lowerBounds
#check @TR05.rankThree_lowerBounds
#print axioms TR05.rankThree_lowerBounds
#check @TR05.condition_measurable
#print axioms TR05.condition_measurable
#check @TR05.law_probability
#print axioms TR05.law_probability
#check @TR05.law_mean
#print axioms TR05.law_mean
#check @TR05.ThickTail.probability
#print axioms TR05.ThickTail.probability
#check @TR05.moments_of_cubic_tail
#print axioms TR05.moments_of_cubic_tail
#check @TR05.ThickTail.moments
#print axioms TR05.ThickTail.moments
#check @TR05.ThickTail.survival
#print axioms TR05.ThickTail.survival
#check @TR05.strict_layer_cake
#print axioms TR05.strict_layer_cake
#check @TR05.moment_finite_of_upper
#print axioms TR05.moment_finite_of_upper
#check @TR05.ThickTail.moment_iff_of_upper
#print axioms TR05.ThickTail.moment_iff_of_upper
#check @TR05.Ordinary.index_none
#print axioms TR05.Ordinary.index_none
#check @TR05.Ordinary.index_some
#print axioms TR05.Ordinary.index_some
#check @TR05.Ordinary.finrank
#print axioms TR05.Ordinary.finrank
#check @TR05.Ordinary.factors_smooth
#print axioms TR05.Ordinary.factors_smooth
#check @TR05.Ordinary.outer_entry
#print axioms TR05.Ordinary.outer_entry
#check @TR05.Ordinary.nonzero
#print axioms TR05.Ordinary.nonzero
#check @TR05.Ordinary.smooth
#print axioms TR05.Ordinary.smooth
#check @TR05.Ordinary.deriv_entry
#print axioms TR05.Ordinary.deriv_entry
#check @TR05.Ordinary.deriv_vanish
#print axioms TR05.Ordinary.deriv_vanish
#check @TR05.Ordinary.deriv_index
#print axioms TR05.Ordinary.deriv_index
#check @TR05.Ordinary.injective
#print axioms TR05.Ordinary.injective
#check @TR05.Ordinary.separated
#print axioms TR05.Ordinary.separated
#check @TR05.Packing.outside
#print axioms TR05.Packing.outside
#check @TR05.Packing.injective_of_detects
#print axioms TR05.Packing.injective_of_detects
#check @TR05.Packing.poleChart_of_detects
#print axioms TR05.Packing.poleChart_of_detects
#check @TR05.Packing.poleChart
#print axioms TR05.Packing.poleChart
#check @TR05.pole_lower
#print axioms TR05.pole_lower
#check @TR05.allRankThree_lowerBounds
#print axioms TR05.allRankThree_lowerBounds
#check @TR05.rankThree_infiniteMean
#print axioms TR05.rankThree_infiniteMean
#check @TR05.RankTwo.detector
#print axioms TR05.RankTwo.detector
#check @TR05.RankTwo.low_zero_imp
#print axioms TR05.RankTwo.low_zero_imp
#check @TR05.RankTwo.injective
#print axioms TR05.RankTwo.injective
#check @TR05.RankTwo.poleChart
#print axioms TR05.RankTwo.poleChart
#check @TR05.RankTwo.Frame.eval_polynomial
#print axioms TR05.RankTwo.Frame.eval_polynomial
#check @TR05.RankTwo.Frame.unique
#print axioms TR05.RankTwo.Frame.unique
#check @TR05.rankTwo_generic
#print axioms TR05.rankTwo_generic
#check @TR05.ThickTail.lowerBounds
#print axioms TR05.ThickTail.lowerBounds
#check @TR05.cube_lowerBounds
#print axioms TR05.cube_lowerBounds
#check @TR05.PoleChart.lowerBounds
#print axioms TR05.PoleChart.lowerBounds
#check @TR05.rankTwo_lowerBounds
#print axioms TR05.rankTwo_lowerBounds
#check @TR05.rankTwo_infiniteMean
#print axioms TR05.rankTwo_infiniteMean
#check @TR05.Cubic.Data.lowerBounds
#print axioms TR05.Cubic.Data.lowerBounds
#check @TR05.Rows.line_ne_zero
#print axioms TR05.Rows.line_ne_zero
#check @TR05.Rows.binary_two
#print axioms TR05.Rows.binary_two
#check @TR05.Rows.occupied
#print axioms TR05.Rows.occupied
#check @TR05.Rows.paired
#print axioms TR05.Rows.paired
#check @TR05.Rows.unused_row
#print axioms TR05.Rows.unused_row
#check @TR05.Rows.unused_col
#print axioms TR05.Rows.unused_col
#check @TR05.Rows.unused_both
#print axioms TR05.Rows.unused_both
#check @TR05.Rows.tangentSum_rank
#print axioms TR05.Rows.tangentSum_rank
#check @TR05.Rows.interpolate
#print axioms TR05.Rows.interpolate
#check @TR05.Rows.unpaired_transfer
#print axioms TR05.Rows.unpaired_transfer
#check @TR05.Rows.first_transfer
#print axioms TR05.Rows.first_transfer
#check @TR05.Rows.second_transfer
#print axioms TR05.Rows.second_transfer
#check @TR05.Rows.own_transfer
#print axioms TR05.Rows.own_transfer
#check @TR05.Rows.constant_limit
#print axioms TR05.Rows.constant_limit
#check @TR05.Rows.limits_rank
#print axioms TR05.Rows.limits_rank
#check @TR05.Rows.unpaired_credit
#print axioms TR05.Rows.unpaired_credit
#check @TR05.Rows.first_credit
#print axioms TR05.Rows.first_credit
#check @TR05.Rows.second_credit
#print axioms TR05.Rows.second_credit
#check @TR05.Rows.own_credit
#print axioms TR05.Rows.own_credit
#check @TR05.Rows.strip_entry
#print axioms TR05.Rows.strip_entry
#check @TR05.Rows.retain
#print axioms TR05.Rows.retain
#check @TR05.Rows.delivery
#print axioms TR05.Rows.delivery
#check @TR05.Rows.liftedCell_bound
#print axioms TR05.Rows.liftedCell_bound
#check @TR05.Rows.donor_rank
#print axioms TR05.Rows.donor_rank
#check @TR05.shiftIndex_ne
#print axioms TR05.shiftIndex_ne
#check @TR05.shiftIndex_perm
#print axioms TR05.shiftIndex_perm
#check @TR05.shift_injective
#print axioms TR05.shift_injective
#check @TR05.block_capacity
#print axioms TR05.block_capacity
#check @TR05.jacobian_eq
#print axioms TR05.jacobian_eq
#check @TR05.ratio_eq_reciprocal
#print axioms TR05.ratio_eq_reciprocal
#check @TR05.tupleD_injective
#print axioms TR05.tupleD_injective
#check @TR05.terracini_action
#print axioms TR05.terracini_action
#check @TR05.condition_eq_reciprocal
#print axioms TR05.condition_eq_reciprocal
#check @TR05.rankThree_sparse_lowerBounds
#print axioms TR05.rankThree_sparse_lowerBounds
#check @TR05.ThickTail.diverges
#print axioms TR05.ThickTail.diverges
#check @TR05.PoleChart.thickTail
#print axioms TR05.PoleChart.thickTail
#check @TR05.PoleChart.infiniteMean
#print axioms TR05.PoleChart.infiniteMean
#check @TR05.Packing.misses
#print axioms TR05.Packing.misses
#check @TR05.Packing.distinctFrom
#print axioms TR05.Packing.distinctFrom
#check @TR05.Packing.sparse
#print axioms TR05.Packing.sparse
#check @TR05.local_volume
#print axioms TR05.local_volume
#check @TR05.volume_of_sums
#print axioms TR05.volume_of_sums
