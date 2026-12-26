import SP03.RayComparison
import SP03.PolarExample
import SP03.PolarLines
import SP03.BallFour
import SP03.SmallHalf
import SP03.SmallObstruction
import SP03.GeoBridgePerturb
import SP03.AlgBridgeLines
import SP03.JointUnmarked
import SP03.FourSplitCensus
import SP03.GlobalRoute
import SP03.BoundaryRouteContact
import SP03.MirrorRouteFlip
import SP03.FourSplitFullCensus
import SP03.BoundarySteps
import SP03.DiagPoleMarked
import SP03.DiagPhaseDecision
import SP03.CaseFlowThirteen
import SP03.FlowRayRequired
import SP03.JetStationary
import SP03.JetMarksFinal
import SP03.JetDeformation
import SP03.JetEquation
import SP03.ConeCriterion
import SP03.FlowTreeChart
import SP03.SymExact

/-! Focused inspection of (14.6). The two changes to the proposed
leading coefficients are deliberately incorrect and must be rejected.
The final group gives the signed equality from the symmetric count. -/
open SP03 SP03.Merge SP03.Series.Flags
set_option exponentiation.threshold 17000
set_option maxRecDepth 30000
set_option maxHeartbeats 6000000

#print Merge.Integral
#print Merge.difference
#print Merge.unscaled
#print Merge.Form.function
#print index
#print cotangentSum
#print localSum
#print contribution
#print residue
#print detRatio
#print Series.Ray.Joint
#print Series.Ray.Slice
#print Series.Ray.RationalCritical
#print Series.Ray.criticalNumber

#check Pack.leading3
#check Pack.leading4
#check Pack.third
#check Pack.fourth
#check Pack.difference_limit
#check transverse_rank
#check transverse_simple
#check residue_eq
#check cotangent_index
#check integral_iff_cotangent
#check Pack.integral_iff_centres
#check Pack.integral_iff_degree
#check Pack.discrepancy
#check Merge.joint_q3
#check Series.Ray.length_ray
#check Series.Ray.generic_level
#check Series.Ray.exceptional_level
#check Series.Ray.ratio_count
#check Series.Ray.signed_total
#check Series.Ray.odd_total
#check Series.Ray.integral_iff_level
#check Series.Ray.integral_iff_ratio

theorem wrong_coefficient_rejected : ¬ Pack.Enough (Pack.function 3) 25 1057 := by
  rw [Pack.collected3]
  decide +kernel

theorem wrong_sign_rejected : ¬ Pack.Enough (Pack.function 4) 21 3984 := by
  rw [Pack.collected4]
  decide +kernel

#print axioms Pack.difference_limit
#print axioms cotangent_index
#print axioms integral_iff_cotangent
#print axioms Pack.integral_iff_degree
#print axioms Pack.discrepancy
#print axioms Series.Ray.integral_iff_ratio
#print axioms Series.Ray.integral_iff_level
#print axioms Series.Ray.exceptional_level
#print axioms wrong_coefficient_rejected
#print axioms wrong_sign_rejected

#print Series.Polar.Rigid
#print Ball.Tape.Input
#print Ball.Tape.Realizes
#check SP03.Series.Polar.gram_bound
#check SP03.Series.Polar.necessary
#check SP03.Series.Polar.excluded
#check SP03.Series.Polar.scalar_test
#check SP03.Series.Polar.length
#check SP03.Series.Polar.central_exclusion
#check SP03.Series.Polar.Example.four
#check SP03.Series.Polar.Example.passes
#check SP03.Series.Polar.Example.no_pole
#check SP03.Ball.slope_bound
#check SP03.Ball.secant
#check SP03.Ball.Record.isolated
#check SP03.Ball.lower
#check SP03.Ball.odd_lower
#check SP03.Ball.cleared
#check SP03.Ball.Scale.sufficient
#check SP03.Ball.Tape.verified
#check SP03.Ball.Tape.scalars
#check SP03.Ball.Tape.rank_four
#check SP03.Ball.Tape.odd
#check SP03.Ball.Tape.sharp_lower
#print axioms SP03.Series.Polar.gram_bound
#print axioms SP03.Series.Polar.necessary
#print axioms SP03.Series.Polar.excluded
#print axioms SP03.Series.Polar.scalar_test
#print axioms SP03.Series.Polar.length
#print axioms SP03.Series.Polar.central_exclusion
#print axioms SP03.Series.Polar.Example.four
#print axioms SP03.Series.Polar.Example.passes
#print axioms SP03.Series.Polar.Example.no_pole
#print axioms SP03.Ball.slope_bound
#print axioms SP03.Ball.secant
#print axioms SP03.Ball.Record.isolated
#print axioms SP03.Ball.lower
#print axioms SP03.Ball.odd_lower
#print axioms SP03.Ball.cleared
#print axioms SP03.Ball.Scale.sufficient
#print axioms SP03.Ball.Tape.verified
#print axioms SP03.Ball.Tape.scalars
#print axioms SP03.Ball.Tape.rank_four
#print axioms SP03.Ball.Tape.odd
#print axioms SP03.Ball.Tape.sharp_lower
#print Series.Polar.Chart.Kernel
#print Series.Polar.Chart.Clean
#print Series.Polar.Chart.Check
#print Series.Polar.Nine.Check
#check SP03.Series.Polar.Chart.chart
#check SP03.Series.Polar.Chart.intertwines
#check SP03.Series.Polar.Chart.gram_zero
#check SP03.Series.Polar.Chart.split
#check SP03.Series.Polar.Chart.regular
#check SP03.Series.Polar.Chart.place
#check SP03.Series.Polar.Chart.separate
#check SP03.Series.Polar.Chart.transfer
#check SP03.Series.Polar.Chart.bounded
#check SP03.Series.Polar.Chart.length
#check SP03.Series.Polar.Nine.size
#check SP03.Series.Polar.Nine.supported
#check SP03.Series.Polar.Nine.chart_exists
#check SP03.Series.Polar.Nine.dimension
#check SP03.Series.Polar.Nine.length
#check SP03.Series.Polar.Nine.finite
#check SP03.Series.Polar.Nine.stable
#check SP03.Series.Polar.Nine.comparison
#print axioms SP03.Series.Polar.Chart.chart
#print axioms SP03.Series.Polar.Chart.intertwines
#print axioms SP03.Series.Polar.Chart.gram_zero
#print axioms SP03.Series.Polar.Chart.split
#print axioms SP03.Series.Polar.Chart.regular
#print axioms SP03.Series.Polar.Chart.place
#print axioms SP03.Series.Polar.Chart.separate
#print axioms SP03.Series.Polar.Chart.transfer
#print axioms SP03.Series.Polar.Chart.bounded
#print axioms SP03.Series.Polar.Chart.length
#print axioms SP03.Series.Polar.Nine.size
#print axioms SP03.Series.Polar.Nine.supported
#print axioms SP03.Series.Polar.Nine.chart_exists
#print axioms SP03.Series.Polar.Nine.dimension
#print axioms SP03.Series.Polar.Nine.length
#print axioms SP03.Series.Polar.Nine.finite
#print axioms SP03.Series.Polar.Nine.stable
#print axioms SP03.Series.Polar.Nine.comparison
#print Series.Polar.Chart.Lines
#check SP03.Series.Polar.Chart.cover
#check SP03.Series.Polar.Chart.Clean.scale
#check SP03.Series.Polar.Chart.Lines.exhaustive
#check SP03.Series.Polar.Chart.Lines.sound
#check SP03.Series.Polar.Nine.check_of_lines
#check SP03.Series.Polar.Nine.lengths
#print axioms SP03.Series.Polar.Chart.cover
#print axioms SP03.Series.Polar.Chart.Clean.scale
#print axioms SP03.Series.Polar.Chart.Lines.exhaustive
#print axioms SP03.Series.Polar.Chart.Lines.sound
#print axioms SP03.Series.Polar.Nine.check_of_lines
#print axioms SP03.Series.Polar.Nine.lengths

#print Series.Small.Stationary
#print Series.Small.strata
#print Series.Small.poles
#print Series.Small.rest
#check SP03.Series.Small.projected_split
#check SP03.Series.Small.central_root
#check SP03.Series.Small.equation_iff
#check SP03.Series.Small.regular
#check SP03.Series.Small.simple
#check SP03.Series.Small.lift
#check SP03.Series.Small.bijective
#check SP03.Series.Small.sector_count
#check SP03.Series.Small.extreme_iff
#check SP03.Series.Small.specialize
#check SP03.Series.Small.mult_product
#check SP03.Series.Small.extreme_multiplicity
#check SP03.Series.Small.rank_four
#check SP03.Series.Small.wall_commutes
#check SP03.Series.Small.partition
#check SP03.Series.Small.forced
#check SP03.Series.Small.residue_stationary
#check SP03.Series.Small.exact_mixed
#check SP03.Series.Small.variations
#check SP03.Series.Small.mixed_regular
#check SP03.Series.Small.mixed_line
#check SP03.Series.Small.regular_lift
#check SP03.Series.Small.mixed_lift
#check SP03.Series.Small.exactly
#check SP03.Series.Small.finite_limits
#check SP03.Series.Small.total
#check SP03.Series.Small.mult_level
#check SP03.Series.Small.allowed
#check SP03.Series.Small.algebraic_levels
#check SP03.Series.Small.wedge_velocity
#check SP03.Series.Small.rank_bound
#check SP03.Series.Small.pole_rank
#check SP03.Series.Small.levels_sum
#check SP03.Series.Small.poles_sum
#check SP03.Series.Small.split_degree
#check SP03.Series.Small.end_levels
#check SP03.Series.Small.four_total
#check SP03.Series.Small.four_odd
#check SP03.Series.Small.integral_iff
#check SP03.Series.Small.mirror
#check SP03.Series.Small.direction_independent
#check SP03.Series.Small.four_split
#check SP03.Series.Small.comparison
#check SP03.Series.Small.independent_fixed
#check SP03.Series.Small.pole_independent
#check SP03.Series.Small.strata_even
#check SP03.Series.Small.reflected_crit
#check SP03.Series.Small.even_at_fixed
#check SP03.Series.Small.poles_even
#check SP03.Series.Small.twice_pairs
#check SP03.Series.Small.pairs_odd
#check SP03.Series.Small.integral_iff_pairs
#check SP03.Series.Small.pairs_lower
#check SP03.Series.Small.two_sides
#check SP03.Series.Small.to_branch
#check SP03.Series.Small.cone_point
#check SP03.Series.Small.tangent
#check SP03.Series.Small.step_jet
#check SP03.Series.Small.chart_unique
#check SP03.Series.Small.leading_pole
#check SP03.Series.Small.pole_jet
#check SP03.Series.Small.one_per_line
#check SP03.Series.Small.equal_price
#check SP03.Series.Small.simple_pole
#check SP03.Series.Small.nonrigid_of_multiple
#check SP03.Series.Small.move_price
#check SP03.Series.Small.fiber_size
#check SP03.Series.Small.period_iff
#check SP03.Series.Small.price_period
#check SP03.Series.Small.odd_exponents
#check SP03.Series.Small.finite_level_support
#check SP03.Series.Small.any_cone
#check SP03.Series.Small.fixed_jet
#check SP03.Series.Small.jet_or_multiple
#print axioms SP03.Series.Small.projected_split
#print axioms SP03.Series.Small.central_root
#print axioms SP03.Series.Small.equation_iff
#print axioms SP03.Series.Small.regular
#print axioms SP03.Series.Small.simple
#print axioms SP03.Series.Small.lift
#print axioms SP03.Series.Small.bijective
#print axioms SP03.Series.Small.sector_count
#print axioms SP03.Series.Small.extreme_iff
#print axioms SP03.Series.Small.specialize
#print axioms SP03.Series.Small.mult_product
#print axioms SP03.Series.Small.extreme_multiplicity
#print axioms SP03.Series.Small.rank_four
#print axioms SP03.Series.Small.wall_commutes
#print axioms SP03.Series.Small.partition
#print axioms SP03.Series.Small.forced
#print axioms SP03.Series.Small.residue_stationary
#print axioms SP03.Series.Small.exact_mixed
#print axioms SP03.Series.Small.variations
#print axioms SP03.Series.Small.mixed_regular
#print axioms SP03.Series.Small.mixed_line
#print axioms SP03.Series.Small.regular_lift
#print axioms SP03.Series.Small.mixed_lift
#print axioms SP03.Series.Small.exactly
#print axioms SP03.Series.Small.finite_limits
#print axioms SP03.Series.Small.total
#print axioms SP03.Series.Small.mult_level
#print axioms SP03.Series.Small.allowed
#print axioms SP03.Series.Small.algebraic_levels
#print axioms SP03.Series.Small.wedge_velocity
#print axioms SP03.Series.Small.rank_bound
#print axioms SP03.Series.Small.pole_rank
#print axioms SP03.Series.Small.levels_sum
#print axioms SP03.Series.Small.poles_sum
#print axioms SP03.Series.Small.split_degree
#print axioms SP03.Series.Small.end_levels
#print axioms SP03.Series.Small.four_total
#print axioms SP03.Series.Small.four_odd
#print axioms SP03.Series.Small.integral_iff
#print axioms SP03.Series.Small.mirror
#print axioms SP03.Series.Small.direction_independent
#print axioms SP03.Series.Small.four_split
#print axioms SP03.Series.Small.comparison
#print axioms SP03.Series.Small.independent_fixed
#print axioms SP03.Series.Small.pole_independent
#print axioms SP03.Series.Small.strata_even
#print axioms SP03.Series.Small.reflected_crit
#print axioms SP03.Series.Small.even_at_fixed
#print axioms SP03.Series.Small.poles_even
#print axioms SP03.Series.Small.twice_pairs
#print axioms SP03.Series.Small.pairs_odd
#print axioms SP03.Series.Small.integral_iff_pairs
#print axioms SP03.Series.Small.pairs_lower
#print axioms SP03.Series.Small.two_sides
#print axioms SP03.Series.Small.to_branch
#print axioms SP03.Series.Small.cone_point
#print axioms SP03.Series.Small.tangent
#print axioms SP03.Series.Small.step_jet
#print axioms SP03.Series.Small.chart_unique
#print axioms SP03.Series.Small.leading_pole
#print axioms SP03.Series.Small.pole_jet
#print axioms SP03.Series.Small.one_per_line
#print axioms SP03.Series.Small.equal_price
#print axioms SP03.Series.Small.simple_pole
#print axioms SP03.Series.Small.nonrigid_of_multiple
#print axioms SP03.Series.Small.move_price
#print axioms SP03.Series.Small.fiber_size
#print axioms SP03.Series.Small.period_iff
#print axioms SP03.Series.Small.price_period
#print axioms SP03.Series.Small.odd_exponents
#print axioms SP03.Series.Small.finite_level_support
#print axioms SP03.Series.Small.any_cone
#print axioms SP03.Series.Small.fixed_jet
#print axioms SP03.Series.Small.jet_or_multiple

#check SP03.Series.Flags.Bridge.critical_iff
#check SP03.Series.Flags.Bridge.kernel_iff
#check SP03.Series.Flags.Bridge.jet_log
#check SP03.Series.Flags.Bridge.stationary_iff
#check SP03.Series.Flags.Bridge.all_variations
#check SP03.Series.Flags.Bridge.clean
#check SP03.Series.Flags.Bridge.excess_apply
#check SP03.Series.Flags.Bridge.block_sign
#check SP03.Series.Flags.Bridge.signedJacobian_sign
#check SP03.Series.Flags.Bridge.totalSigns_index
#check SP03.Series.Flags.Bridge.signs_odd
#check SP03.Series.Flags.Bridge.incidence_range
#check SP03.Series.Flags.Bridge.projected
#check SP03.Series.Flags.Bridge.tests_onto
#check SP03.Series.Flags.Bridge.nullity
#check SP03.Series.Flags.Bridge.excess_dimension
#check SP03.Series.Flags.Bridge.perturb_apply
#check SP03.Series.Flags.Bridge.perturb_det
#check SP03.Series.Flags.Bridge.same_dimension
#check SP03.Series.Flags.Bridge.perturbed_hessian
#check SP03.Series.AlgBridge.eigen_direction_iff
#check SP03.Series.AlgBridge.rank_bound
#check SP03.Series.AlgBridge.rank_four
#check SP03.Series.AlgBridge.core_lift
#check SP03.Series.AlgBridge.conic_iff
#check SP03.Series.AlgBridge.conic_direction_iff
#check SP03.Series.AlgBridge.recover
#check SP03.Series.AlgBridge.independent_of_transpose
#check SP03.Series.AlgBridge.projective_direction
#check SP03.Series.AlgBridge.projective_injective
#check SP03.Series.AlgBridge.marked_count
#check SP03.Series.AlgBridge.two_marks
#check SP03.Series.Gauge.Plane.Pole.Cut.Verify.Symmetric.fourth
#check SP03.Series.JointBridge.no_symmetric_direction
#check SP03.Series.JointBridge.symmetric_finite
#check SP03.Series.JointBridge.Phase.equal_card
#check SP03.Series.JointBridge.Phase.finite
#check SP03.Series.JointBridge.Phase.exclusion
#check SP03.Series.JointBridge.Phase.integral
#check SP03.Series.JointBridge.Unmarked.obstruction
#check SP03.Series.JointBridge.Unmarked.at_prime
#check SP03.Triple.FourSplit.singleton
#check SP03.Triple.FourSplit.halves
#check SP03.Triple.FourSplit.intersections
#check SP03.Triple.FourSplit.fully_split
#check SP03.Triple.FourSplit.split_points
#check SP03.Triple.FourSplit.sector_iff
#check SP03.Triple.FourSplit.invol_trace
#check SP03.Triple.FourSplit.signed_trace
#check SP03.Triple.FourSplit.length_formula
#check SP03.Triple.FourSplit.sector_bound
#check SP03.Triple.FourSplit.odd_of_integral
#check SP03.Triple.FourSplit.Twist.reverses
#check SP03.Triple.FourSplit.parity_dim
#check SP03.Triple.FourSplit.diagonal_length
#check SP03.Triple.FourSplit.correction
#check SP03.Triple.FourSplit.degree_formula
#check SP03.Triple.FourSplit.test_with_loss
#check SP03.Triple.FourSplit.test_integral
#check SP03.Triple.FourSplit.reg_bounds
#check SP03.Triple.FourSplit.partition_reg
#check SP03.Triple.FourSplit.Change.equal
#check SP03.Triple.FourSplit.partition_free
#check SP03.Triple.FourSplit.census_regular
#check SP03.Triple.FourSplit.orbit_bounds
#check SP03.Triple.FourSplit.orbit_test
#check SP03.Series.Flags.Bridge.Presented.unique
#check SP03.Series.Flags.Bridge.extension_regular
#check SP03.Series.Flags.Bridge.extension_differential
#check SP03.Series.Flags.Bridge.extension_orientation
#check SP03.Series.BoundaryRoute.resonance
#check SP03.Series.BoundaryRoute.cut_count
#check SP03.Series.BoundaryRoute.selection
#check SP03.Series.BoundaryRoute.window
#check SP03.Series.BoundaryRoute.edge_diagonal
#check SP03.Series.BoundaryRoute.contact
#check SP03.Series.MirrorRoute.no_mirror_direction
#check SP03.Series.MirrorRoute.off_block_leading
#check SP03.Series.MirrorRoute.mirror_bounded
#check SP03.Series.MirrorRoute.mirror_finite
#check SP03.Series.MirrorRoute.no_opposite_direction
#check SP03.Series.MirrorRoute.opposite_leading
#check SP03.Series.MirrorRoute.opposite_bounded
#check SP03.Series.MirrorRoute.opposite_finite
#check SP03.Series.MirrorRoute.opposite_card
#check SP03.Triple.FourSplit.Quarter.Lift.reverses
#check SP03.Triple.FourSplit.mirror_dim
#check SP03.Triple.FourSplit.length_thirty_two
#check SP03.Triple.FourSplit.correction_thirty_two
#check SP03.Triple.FourSplit.test_thirty_two
#check SP03.Triple.FourSplit.test_763
#check SP03.Triple.FourSplit.Extra.split_count
#check SP03.Triple.FourSplit.Rolls.sym_count
#check SP03.Triple.FourSplit.Rolls.rest_count
#check SP03.Triple.FourSplit.Imaginary.equal
#check SP03.Triple.FourSplit.Census32.sym
#check SP03.Triple.FourSplit.Census32.rest
#check SP03.Triple.FourSplit.Census32.census
#check SP03.Triple.FourSplit.Census32.thirty_two
#check SP03.Triple.FourSplit.Census32.comparison
#check SP03.Triple.FourSplit.Census32.equivalent
#check SP03.Window.Boundary.split
#check SP03.Window.Boundary.bound
#check SP03.Window.Boundary.closed
#check SP03.Window.Boundary.mirror
#check SP03.Window.Boundary.symmetric
#check SP03.Window.Boundary.propagate
#check SP03.Window.Boundary.minor
#check SP03.Window.Boundary.transfer
#check SP03.Window.Boundary.plateau
#check SP03.Window.Boundary.Step.upper
#check SP03.Window.Boundary.criterion
#check SP03.Window.Boundary.mirror_eight
#check SP03.Window.Boundary.symmetric_seven
#check SP03.Triple.FourSplit.Diagonal.finite_iff
#check SP03.Triple.FourSplit.Diagonal.finite_iff_positive
#check SP03.Triple.FourSplit.Diagonal.lower
#check SP03.Triple.FourSplit.Diagonal.degree_of_positive
#check SP03.Triple.FourSplit.Diagonal.Part.length
#check SP03.Triple.FourSplit.Diagonal.residual_length
#check SP03.Triple.FourSplit.Diagonal.character_count
#check SP03.Triple.FourSplit.Diagonal.reg_loss
#check SP03.Triple.FourSplit.Diagonal.character_763
#check SP03.Triple.FourSplit.Diagonal.generic
#check SP03.Triple.FourSplit.Diagonal.no_equality
#check SP03.Triple.FourSplit.Diagonal.layer_length
#check SP03.Triple.FourSplit.Diagonal.count_points
#check SP03.Triple.FourSplit.Diagonal.singular_count
#check SP03.Triple.FourSplit.Diagonal.exponent
#check SP03.Triple.FourSplit.Diagonal.first_order
#check SP03.Triple.FourSplit.Diagonal.singular_bound
#check SP03.Triple.FourSplit.Diagonal.packet_lower
#check SP03.Triple.FourSplit.Diagonal.packet_budget
#check SP03.Triple.FourSplit.Diagonal.reduced_iff
#check SP03.Triple.FourSplit.Diagonal.sharp
#check SP03.Triple.FourSplit.Diagonal.positive_loss
#check SP03.Series.DiagonalLoss.raise_order
#check SP03.Series.DiagonalLoss.contract
#check SP03.Series.DiagonalLoss.escape_product
#check SP03.Series.DiagonalLoss.bounded_membership
#check SP03.Series.DiagonalLoss.length_le_bounded
#check SP03.Series.DiagonalLoss.bounded_le_length
#check SP03.Series.DiagonalLoss.bounded_length
#check SP03.Series.DiagonalLoss.length_add_poles
#check SP03.Series.DiagonalLoss.perturb
#check SP03.Series.DiagonalLoss.generic_pole
#check SP03.Series.DiagonalLoss.strict_of_pole
#check SP03.Series.DiagonalLoss.equality_iff_integral
#check SP03.Series.DiagonalLoss.loss_eq_poles
#check SP03.Series.DiagonalLoss.loss_iff
#check SP03.Series.DiagonalLoss.pole_consequences
#check SP03.Series.DiagonalLoss.independent_input
#check SP03.Series.DiagonalLoss.any_pole_iff
#check SP03.Series.DiagonalLoss.ray_criterion
#check SP03.Series.DiagonalLoss.count_four
#check SP03.Series.DiagonalLoss.exact_ray
#check SP03.Series.DiagonalLoss.stationary_iff
#check SP03.Series.DiagonalLoss.moving_equiv
#check SP03.Series.DiagonalLoss.length_add_moving
#check SP03.Series.DiagonalLoss.regular_add_poles
#check SP03.Series.DiagonalLoss.strict_regular
#check SP03.Series.DiagonalLoss.reg_bound
#check SP03.Series.DiagonalLoss.rank_four
#check SP03.Series.DiagonalLoss.packet_bound
#check SP03.Series.DiagPole.Pair.metric
#check SP03.Series.DiagPole.Pair.alt
#check SP03.Series.DiagPole.Pair.lag
#check SP03.Series.DiagPole.Pair.eig
#check SP03.Series.DiagPole.Pair.realize
#check SP03.Series.DiagPole.frames
#check SP03.Series.DiagPole.Plan.Y_sp
#check SP03.Series.DiagPole.Plan.T_skew
#check SP03.Series.DiagPole.Frame.critical_pair
#check SP03.Series.DiagPole.Plan.moving
#check SP03.Series.DiagPole.pole
#check SP03.Series.DiagPole.quadratic_escape
#check SP03.Series.DiagPole.not_integral
#check SP03.Series.DiagPole.strict
#check SP03.Series.DiagPole.every_ray
#check SP03.Series.DiagPole.lower_of_large
#check SP03.Series.DiagPole.excludes_763
#check SP03.Series.DiagPole.incompatible
#check SP03.Series.DiagPole.corrected_target
#check SP03.Series.DiagPole.packet_target
#check SP03.Series.DiagPole.regular_gap
#check SP03.Series.DiagPole.rank_four
#check SP03.Series.DiagPole.remainder_bound
#check SP03.Series.DiagPole.remainder_strict
#check SP03.Series.DiagPole.packet_gap
#check SP03.Series.DiagPole.lead_rank
#check SP03.Series.DiagPole.frame_lead
#check SP03.Series.DiagPole.exact_lead
#check SP03.Series.DiagPole.quadratic_leading
#check SP03.Series.DiagPole.from_frame
#check SP03.Series.DiagPole.root_ok
#check SP03.Series.DiagPole.profile
#check SP03.Series.DiagPole.realized_family
#check SP03.Series.DiagPole.realized_point
#check SP03.Series.DiagPole.Realizes.independent
#check SP03.Series.DiagPole.marked_poles
#check SP03.Series.DiagPole.sixteen
#check SP03.Series.DiagPhase.Witnesses
#check SP03.Series.DiagPhase.Packets
#check SP03.Series.DiagPhase.generic
#check SP03.Series.DiagPhase.Data.derivative
#check SP03.Series.DiagPhase.Data.roots
#check SP03.Series.DiagPhase.Data.simple
#check SP03.Series.DiagPhase.Data.regular
#check SP03.Series.DiagPhase.Data.locus_inj
#check SP03.Series.DiagPhase.conic
#check SP03.Series.DiagPhase.xyz_inj
#check SP03.Series.DiagPhase.separate
#check SP03.Series.DiagPhase.fixed_count
#check SP03.Series.DiagPhase.reciprocal
#check SP03.Series.DiagPhase.quarters
#check SP03.Series.DiagPhase.many
#check SP03.Series.DiagPhase.total
#check SP03.Series.DiagPhase.rates
#check SP03.Series.DiagPhase.poles
#check SP03.Series.DiagPhase.gap
#check SP03.Series.DiagPhase.penalty
#check SP03.Series.DiagPhase.regular
#check SP03.Series.DiagPhase.lower
#check SP03.Series.DiagPhase.odd_lower
#check SP03.Series.DiagPhase.all_cases
#check SP03.Series.DiagPhase.thirteenth
#check SP03.Series.DiagPhase.generic_split
#check SP03.Series.DiagPhase.trace_regular
#check SP03.Series.DiagPhase.trace_start
#check SP03.Series.DiagPhase.trace_simple
#check SP03.Series.DiagPhase.exhaust
#check SP03.Series.DiagPhase.eighteen
#check SP03.Series.DiagPhase.velocity
#check SP03.Series.DiagPhase.speeds
#check SP03.Series.DiagPhase.Through
#check SP03.Series.DiagPhase.dw_balance
#check SP03.Series.DiagPhase.invariant_zero
#check SP03.Series.DiagPhase.not_balanced
#check SP03.Series.DiagPhase.normal_tangent
#check SP03.Series.DiagPhase.data_tangent
#check SP03.Series.DiagPhase.meets
#check SP03.Series.DiagPhase.extra
#check SP03.Series.DiagPhase.finite_at_target
#check SP03.Series.DiagPhase.large_cases
#check SP03.Series.DiagPhase.criterion
#check SP03.Series.DiagPhase.no_base
#check SP03.Series.DiagPhase.test_nonzero
#check SP03.Series.DiagPhase.simultaneous
#check SP03.Series.DiagPhase.transversal
#check SP03.Series.DiagPhase.degree_lower
#check SP03.Series.DiagPhase.sharp
#check SP03.Series.DiagPhase.unique_case
#check SP03.Series.DiagPhase.upper_tests
#check SP03.Series.DiagPhase.equation_iff

#check SP03.CaseFlow.free
#check SP03.CaseFlow.square
#check SP03.CaseFlow.paired
#check SP03.CaseFlow.radical
#check SP03.CaseFlow.jumps_eq
#check SP03.CaseFlow.jumps_perm
#check SP03.CaseFlow.gap_step
#check SP03.CaseFlow.eliminate
#check SP03.CaseFlow.first_step
#check SP03.CaseFlow.contract_eq
#check SP03.Series.DiagPhase.spin_injection
#check SP03.Series.DiagPhase.branch_card
#check SP03.Series.DiagPhase.branch_rates
#check SP03.Series.DiagPhase.exhaustive
#check SP03.Series.DiagPhase.split_ray
#check SP03.Series.DiagPhase.Jet.mul
#check SP03.Series.DiagPhase.small_inverse
#check SP03.Series.DiagPhase.cayley_sp
#check SP03.Series.DiagPhase.curve
#check SP03.Series.DiagPhase.actual
#check SP03.Series.DiagPhase.extract
#check SP03.Series.DiagPhase.available
#check SP03.Series.DiagPhase.jet_through
#check SP03.Series.DiagPhase.through_all
#check SP03.Series.DiagPhase.from_ceiling
#check SP03.Series.DiagPhase.case_thirteen
#check SP03.Series.DiagPhase.ray_complete
#check SP03.FlowFreeBound.realize
#check SP03.FlowFree.At.small
#check SP03.FlowFree.lhs_ok
#check SP03.FlowFree.applyJac_ok
#check SP03.FlowFree.certify
#check SP03.FlowFree.Archive.checked
#check SP03.FlowFree.separated
#check SP03.FlowFree.certified_family
#check SP03.FlowFree.free_orbits
#check SP03.Triple.FourSplit.FlowFreeOrbit.persists
#check SP03.Triple.FourSplit.FlowFreeOrbit.transfer
#check SP03.Triple.FourSplit.FlowFreeOrbit.lower
#check SP03.Triple.FourSplit.FlowOrbit.eight
#check SP03.Triple.FourSplit.FlowOrbit.Asymmetric.twenty
#check SP03.Triple.FourSplit.FlowOrbit.Symmetric.twenty_seven
#check SP03.Series.DiagPhase.PolynomialArc.Ends.independent
#check SP03.Series.DiagPhase.PolynomialArc.transit
#check SP03.Series.DiagPhase.PolynomialArc.loop
#check SP03.Series.DiagPhase.PolynomialArc.interpolate
#check SP03.Series.DiagPhase.PolynomialArc.transverse
#check SP03.Series.DiagPhase.PolynomialArc.through
#check SP03.Series.DiagPhase.PolynomialArc.test_through
#check SP03.Series.DiagPhase.Residual.Test.identity
#check SP03.Series.DiagPhase.Residual.by_det
#check SP03.Series.DiagPhase.Residual.JetTest.valid
#check SP03.Series.DiagPhase.Residual.Approx.seed
#check SP03.Series.DiagPhase.Residual.Certified.seed
#check SP03.Series.DiagPhase.FlowPole.correction
#check SP03.Series.DiagPhase.FlowPole.Chart.seed
#check SP03.Series.DiagPhase.FlowPole.fixed_count
#check SP03.Series.DiagPhase.FlowPole.local_of_charts
#check SP03.Series.DiagPhase.FlowPole.Binary.seed
#check SP03.Series.DiagPhase.FlowPole.Six.all
#check SP03.Series.DiagPhase.FlowPole.moving_of_one
#check SP03.Series.DiagPhase.FlowPole.seven_count
#check SP03.Series.DiagPhase.FlowPole.SevenTests.seeds
#check SP03.Series.DiagPhase.FlowPole.seven_through
#check SP03.Series.DiagPhase.FlowPole.ranks_injective
#check SP03.Series.DiagPhase.FlowPole.centers_ok
#check SP03.CaseFlow.Arrangement.simple_costs
#check SP03.CaseFlow.Arrangement.sum_wall
#check SP03.CaseFlow.Arrangement.value_words
#check SP03.CaseFlow.Arrangement.value_contract
#check SP03.CaseFlow.Arrangement.value_shift
#check SP03.CaseFlow.Arrangement.capacity_words
#check SP03.CaseFlow.Arrangement.capacity_formula
#check SP03.CaseFlow.Arrangement.Chains.cross_factors
#check SP03.CaseFlow.Arrangement.Chains.capacity_run
#check SP03.CaseFlow.Traversal.run_words
#check SP03.CaseFlow.Traversal.run_contract
#check SP03.CaseFlow.Packed.gap
#check SP03.CaseFlow.Packed.normalized
#check SP03.CaseFlow.Packed.on_left
#check SP03.CaseFlow.Packed.on_stop
#check SP03.CaseFlow.Packed.Orbit.weights
#check SP03.CaseFlow.Packed.Record.Ready.total_eq
#check SP03.CaseFlow.Packed.Cover.cell
#check SP03.CaseFlow.Packed.Cover.contract
#check SP03.CaseFlow.Packed.Cover.complete_vertices
#check SP03.CaseFlow.Packed.length_formula
#check SP03.CaseFlow.Packed.regular
#check SP03.CaseFlow.Packed.route_mass
#check SP03.CaseFlow.Packed.exponent_pair
#check SP03.CaseFlow.Packed.pair_cost
#check SP03.CaseFlow.Packed.chart_pair
#check SP03.CaseFlow.Packed.rank_powers
#check SP03.Series.DiagPhase.PolynomialArc.packets
#check SP03.Series.DiagPhase.PolynomialArc.regular_bound
#check SP03.Series.DiagPhase.PolynomialArc.rank_four
#check SP03.Series.DiagPhase.PolynomialArc.odd_bound
#check SP03.Series.DiagPhase.PolynomialArc.sector
#check SP03.Series.DiagPhase.PolynomialArc.at_most_thirteen
#check SP03.Series.DiagPhase.PolynomialArc.window
#check SP03.Series.DiagPhase.PolynomialArc.remaining_cases
#check SP03.Series.DiagPhase.PolynomialArc.complete_iff
#check SP03.Series.DiagPhase.PolynomialArc.from_through
#check SP03.Series.DiagPhase.PolynomialArc.from_tests
#check SP03.Series.DiagPhase.PolynomialArc.thirteen
#check SP03.Series.DiagPhase.PolynomialArc.via_indices
#check SP03.Series.DiagPhase.PolynomialArc.via_uniform
#check SP03.Series.DiagPhase.Residual.CoeffTest.certified
#check SP03.Series.DiagPhase.Residual.CoeffTest.seed
#check SP03.FlowModuli.exact_degree
#check SP03.FlowModuli.one_point
#check SP03.FlowModuli.stein
#check SP03.FlowModuli.pair_exact
#check SP03.FlowModuli.pair
#check SP03.FlowModuli.target
#check SP03.FlowModuli.target_stein
#check SP03.FlowModuli.equation14
#check SP03.FlowModuli.proposed_split
#check SP03.Series.DiagPhase.Residual.CoeffTest.stable
#check SP03.Series.DiagPhase.Residual.Candidates.move
#check SP03.Series.DiagPhase.Residual.Candidates.count
#check SP03.Series.DiagPhase.Residual.single
#check SP03.Series.DiagPhase.Residual.single_complete
#check SP03.Series.DiagPhase.FlowPole.FreeRay.joint
#check SP03.Series.DiagPhase.FlowPole.free_exists
#check SP03.Series.DiagPhase.FlowPole.velocity_conj
#check SP03.Series.DiagPhase.FlowPole.simpleCut_two
#check SP03.Series.DiagPhase.FlowPole.replace_free
#check SP03.Series.DiagPhase.FlowPole.moving_swap
#check SP03.Series.DiagPhase.FlowPole.swappable_exists
#check SP03.Series.DiagPhase.FlowPole.seven_rays
#check SP03.Series.DiagPhase.FlowPole.seven_lower
#check SP03.Series.DiagPhase.FlowPole.seven_degree
#check SP03.Series.DiagPhase.FlowPole.weights
#check SP03.Series.DiagPhase.FlowPole.partial_degree
#check SP03.Series.DiagPhase.FlowPole.one_example
#check SP03.Series.DiagPhase.FlowPole.required_fixed
#check SP03.Series.DiagPhase.FlowPole.required_moving
#check SP03.Series.BoundaryRoute.bracket_ne
#check SP03.Series.BoundaryRoute.double_balance
#check SP03.Series.BoundaryRoute.forced_edge
#check SP03.Series.BoundaryRoute.edge_ne
#check SP03.Series.BoundaryRoute.edge_injective
#check SP03.Series.Jet.expHigh_critical
#check SP03.Series.Jet.expHigh_adjust
#check SP03.Series.Jet.critical_limit_cofinal
#check SP03.Series.Jet.direction
#check SP03.Series.Jet.improve
#check SP03.Series.Jet.assemble_hom
#check SP03.Series.Jet.straighten
#check SP03.Series.Jet.transport
#check SP03.Series.Jet.retract
#check SP03.Series.Jet.correct_critical
#check SP03.Series.Jet.retract_product
#check SP03.Series.Jet.correct_right
#check SP03.Series.Jet.right_iff
#check SP03.Series.Jet.RightFinite.verified
#check SP03.Series.Jet.FiniteJet.verified
#check SP03.Series.Jet.lift_right
#check SP03.Series.Jet.lift_original
#check SP03.Series.Jet.finite_lift
#check SP03.Series.Jet.sizes
#check SP03.Series.Jet.Fixed.exampleOf
#check SP03.Series.Jet.fixed_iff
#check SP03.Series.Jet.exact_ray
#check SP03.Series.Jet.ramified_hit
#check SP03.Series.JetFrame.Plan.moving
#check SP03.Series.JetFrame.normal_pair
#check SP03.Series.JetFrame.canonical_valid
#check SP03.Series.JetFrame.canonical_finite
#check SP03.Series.JetFrame.velocity
#check SP03.Series.JetFrame.conic_realizes
#check SP03.Series.JetFrame.reduced_eq
#check SP03.Series.JetFrame.span
#check SP03.Series.JetFrame.pairing_iff
#check SP03.Series.Jet.action
#check SP03.Series.JetFrame.moving_example
#check SP03.Series.JetSpot.imaginary
#check SP03.Series.JetSpot.joint
#check SP03.Series.JetSpot.both
#check SP03.Series.JetSpot.angular
#check SP03.Series.JetSpot.prepared
#check SP03.Series.Jet.moving
#check SP03.Series.Jet.all_sixteen
#check SP03.Series.Jet.sixteen
#check SP03.Series.Jet.with_regular
#check SP03.Series.Jet.rank_four
#check SP03.Series.Jet.six_degree
#check SP03.Series.JetSpot.residue_root
#check SP03.Series.JetSpot.Safe.lift
#check SP03.Series.JetSpot.safe_angle
#check SP03.Series.JetSpot.check_all
#check SP03.Series.JetSpot.eight
#check SP03.Series.JetFrame.curve
#check SP03.Series.Jet.second_action
#check SP03.Series.JetFrame.spin_solve
#check SP03.Series.JetFrame.spin_velocity
#check SP03.Series.JetSpot.Station.hit
#check SP03.Series.Jet.half_count
#check SP03.Series.Jet.stationary
#check SP03.Series.Jet.stationary_poles
#check SP03.Series.Jet.regular_stationary
#check SP03.Series.Jet.degree_stationary
#check SP03.Series.Jet.odd_stationary
#check SP03.Series.Jet.sector_stationary
#check SP03.Series.JetSpot.mark_units
#check SP03.Series.JetSpot.mark_zero
#check SP03.Series.JetFrame.cube
#check SP03.Series.JetFrame.mark_solve
#check SP03.Series.JetFrame.third_hit
#check SP03.Series.JetMark.marked_pole
#check SP03.Series.Jet.Mixed.marks_count
#check SP03.Series.Jet.Mixed.all_count
#check SP03.Series.Jet.regular_marked
#check SP03.Series.Jet.degree_marked
#check SP03.Series.Jet.odd_marked
#check SP03.Series.Jet.sector_marked
#check SP03.Series.Jet.cases_marked
#check SP03.Series.Jet.window_marked
#check SP03.Series.JetFrame.Plan.shifted_critical
#check SP03.Series.JetFrame.trace_solve
#check SP03.Series.JetFrame.trace_left
#check SP03.Series.JetFrame.trace_shell
#check SP03.Series.JetFrame.TraceFlow.solve
#check SP03.Series.JetSpot.trace_identities
#check SP03.Series.JetSpot.Trace.checks
#check SP03.Series.JetSpot.Trace.four
#check SP03.Series.JetFrame.trace_hit
#check SP03.Series.JetSpot.Trace.Contact.hit
#check SP03.Series.Jet.Combined.count
#check SP03.Series.Jet.all_poles
#check SP03.Series.Jet.regular_and_poles
#check SP03.Series.Jet.degree_lower
#check SP03.Series.Jet.odd_lower
#check SP03.Series.Jet.case_index
#check SP03.Series.Jet.case_thirteen
#check SP03.Series.Jet.sector_lower
#check SP03.Series.Jet.first_escape
#check SP03.Series.Jet.escape_lower
#check SP03.Series.Jet.budget
#check SP03.Series.Jet.centre_lower
#check SP03.Series.Jet.index_lower
#check SP03.Series.Jet.exact_iff_ceiling
#check SP03.Series.Jet.equation_iff
#check SP03.Series.Jet.odd_iff
#check SP03.Series.Jet.exact_iff_central
#check SP03.Series.Jet.from_ceiling
#check SP03.Series.Jet.residual

#print SP03.Series.PoleVariation.ChartTest
#print SP03.Series.PoleVariation.ConicPoles
#check SP03.Series.PoleVariation.fixed_of_orthogonal
#check SP03.Series.PoleVariation.stable
#check SP03.Series.PoleVariation.invariant
#check SP03.Series.PoleVariation.supplies
#check SP03.Series.PoleVariation.full_velocity
#check SP03.Series.PoleVariation.through
#check SP03.Series.PoleVariation.ready
#check SP03.Series.PoleVariation.Ready.independent
#check SP03.Series.PoleVariation.free_start
#check SP03.Series.PoleVariation.probe
#check SP03.Series.PoleVariation.cost_first
#check SP03.Series.PoleVariation.cost_zero
#check SP03.Series.PoleVariation.compare_counts
#check SP03.Series.PoleVariation.negativeProfile_count
#check SP03.Series.PoleVariation.multiplicity_difference
#check SP03.Series.PoleVariation.compare_profiles
#check SP03.Series.PoleVariation.reading_order
#check SP03.Series.PoleVariation.reading_rigid
#check SP03.Series.PoleVariation.fixed_product
#check SP03.Series.PoleVariation.CutProduct.uniform_product
#check SP03.Series.PoleVariation.product_form
#check SP03.Series.PoleVariation.slope
#check SP03.Series.PoleVariation.slope_auto
#check SP03.Series.PoleVariation.substitute
#check SP03.Series.PoleVariation.rigid_drive
#check SP03.Series.PoleVariation.cutoff
#check SP03.Series.PoleVariation.cutoff_equal
#check SP03.Series.PoleVariation.all_orders
#check SP03.Series.PoleVariation.preserved
#check SP03.Series.PoleVariation.through_every
#check SP03.Series.PoleVariation.singular_gap
#check SP03.Series.PoleVariation.thirteen_iff
#check SP03.Series.PoleVariation.polar_test
#check SP03.Series.PoleVariation.chart_case
#check SP03.Series.PoleVariation.chart_equation
#print SP03.Series.DiagPhase.LocalPoles
#print SP03.Series.DiagPhase.Thirteen
#print SP03.Series.DiagPhase.Exhaustive
#print axioms SP03.Series.Flags.Bridge.critical_iff
#print axioms SP03.Series.Flags.Bridge.kernel_iff
#print axioms SP03.Series.Flags.Bridge.jet_log
#print axioms SP03.Series.Flags.Bridge.stationary_iff
#print axioms SP03.Series.Flags.Bridge.all_variations
#print axioms SP03.Series.Flags.Bridge.clean
#print axioms SP03.Series.Flags.Bridge.excess_apply
#print axioms SP03.Series.Flags.Bridge.block_sign
#print axioms SP03.Series.Flags.Bridge.signedJacobian_sign
#print axioms SP03.Series.Flags.Bridge.totalSigns_index
#print axioms SP03.Series.Flags.Bridge.signs_odd
#print axioms SP03.Series.Flags.Bridge.incidence_range
#print axioms SP03.Series.Flags.Bridge.projected
#print axioms SP03.Series.Flags.Bridge.tests_onto
#print axioms SP03.Series.Flags.Bridge.nullity
#print axioms SP03.Series.Flags.Bridge.excess_dimension
#print axioms SP03.Series.Flags.Bridge.perturb_apply
#print axioms SP03.Series.Flags.Bridge.perturb_det
#print axioms SP03.Series.Flags.Bridge.same_dimension
#print axioms SP03.Series.Flags.Bridge.perturbed_hessian
#print axioms SP03.Series.AlgBridge.eigen_direction_iff
#print axioms SP03.Series.AlgBridge.rank_bound
#print axioms SP03.Series.AlgBridge.rank_four
#print axioms SP03.Series.AlgBridge.core_lift
#print axioms SP03.Series.AlgBridge.conic_iff
#print axioms SP03.Series.AlgBridge.conic_direction_iff
#print axioms SP03.Series.AlgBridge.recover
#print axioms SP03.Series.AlgBridge.independent_of_transpose
#print axioms SP03.Series.AlgBridge.projective_direction
#print axioms SP03.Series.AlgBridge.projective_injective
#print axioms SP03.Series.AlgBridge.marked_count
#print axioms SP03.Series.AlgBridge.two_marks
#print axioms SP03.Series.Gauge.Plane.Pole.Cut.Verify.Symmetric.fourth
#print axioms SP03.Series.JointBridge.no_symmetric_direction
#print axioms SP03.Series.JointBridge.symmetric_finite
#print axioms SP03.Series.JointBridge.Phase.equal_card
#print axioms SP03.Series.JointBridge.Phase.finite
#print axioms SP03.Series.JointBridge.Phase.exclusion
#print axioms SP03.Series.JointBridge.Phase.integral
#print axioms SP03.Series.JointBridge.Unmarked.obstruction
#print axioms SP03.Series.JointBridge.Unmarked.at_prime
#print axioms SP03.Triple.FourSplit.singleton
#print axioms SP03.Triple.FourSplit.halves
#print axioms SP03.Triple.FourSplit.intersections
#print axioms SP03.Triple.FourSplit.fully_split
#print axioms SP03.Triple.FourSplit.split_points
#print axioms SP03.Triple.FourSplit.sector_iff
#print axioms SP03.Triple.FourSplit.invol_trace
#print axioms SP03.Triple.FourSplit.signed_trace
#print axioms SP03.Triple.FourSplit.length_formula
#print axioms SP03.Triple.FourSplit.sector_bound
#print axioms SP03.Triple.FourSplit.odd_of_integral
#print axioms SP03.Triple.FourSplit.Twist.reverses
#print axioms SP03.Triple.FourSplit.parity_dim
#print axioms SP03.Triple.FourSplit.diagonal_length
#print axioms SP03.Triple.FourSplit.correction
#print axioms SP03.Triple.FourSplit.degree_formula
#print axioms SP03.Triple.FourSplit.test_with_loss
#print axioms SP03.Triple.FourSplit.test_integral
#print axioms SP03.Triple.FourSplit.reg_bounds
#print axioms SP03.Triple.FourSplit.partition_reg
#print axioms SP03.Triple.FourSplit.Change.equal
#print axioms SP03.Triple.FourSplit.partition_free
#print axioms SP03.Triple.FourSplit.census_regular
#print axioms SP03.Triple.FourSplit.orbit_bounds
#print axioms SP03.Triple.FourSplit.orbit_test
#print axioms SP03.Series.Flags.Bridge.Presented.unique
#print axioms SP03.Series.Flags.Bridge.extension_regular
#print axioms SP03.Series.Flags.Bridge.extension_differential
#print axioms SP03.Series.Flags.Bridge.extension_orientation
#print axioms SP03.Series.BoundaryRoute.resonance
#print axioms SP03.Series.BoundaryRoute.cut_count
#print axioms SP03.Series.BoundaryRoute.selection
#print axioms SP03.Series.BoundaryRoute.window
#print axioms SP03.Series.BoundaryRoute.edge_diagonal
#print axioms SP03.Series.BoundaryRoute.contact
#print axioms SP03.Series.MirrorRoute.no_mirror_direction
#print axioms SP03.Series.MirrorRoute.off_block_leading
#print axioms SP03.Series.MirrorRoute.mirror_bounded
#print axioms SP03.Series.MirrorRoute.mirror_finite
#print axioms SP03.Series.MirrorRoute.no_opposite_direction
#print axioms SP03.Series.MirrorRoute.opposite_leading
#print axioms SP03.Series.MirrorRoute.opposite_bounded
#print axioms SP03.Series.MirrorRoute.opposite_finite
#print axioms SP03.Series.MirrorRoute.opposite_card
#print axioms SP03.Triple.FourSplit.Quarter.Lift.reverses
#print axioms SP03.Triple.FourSplit.mirror_dim
#print axioms SP03.Triple.FourSplit.length_thirty_two
#print axioms SP03.Triple.FourSplit.correction_thirty_two
#print axioms SP03.Triple.FourSplit.test_thirty_two
#print axioms SP03.Triple.FourSplit.test_763
#print axioms SP03.Triple.FourSplit.Extra.split_count
#print axioms SP03.Triple.FourSplit.Rolls.sym_count
#print axioms SP03.Triple.FourSplit.Rolls.rest_count
#print axioms SP03.Triple.FourSplit.Imaginary.equal
#print axioms SP03.Triple.FourSplit.Census32.sym
#print axioms SP03.Triple.FourSplit.Census32.rest
#print axioms SP03.Triple.FourSplit.Census32.census
#print axioms SP03.Triple.FourSplit.Census32.thirty_two
#print axioms SP03.Triple.FourSplit.Census32.comparison
#print axioms SP03.Triple.FourSplit.Census32.equivalent
#print axioms SP03.Window.Boundary.split
#print axioms SP03.Window.Boundary.bound
#print axioms SP03.Window.Boundary.closed
#print axioms SP03.Window.Boundary.mirror
#print axioms SP03.Window.Boundary.symmetric
#print axioms SP03.Window.Boundary.propagate
#print axioms SP03.Window.Boundary.minor
#print axioms SP03.Window.Boundary.transfer
#print axioms SP03.Window.Boundary.plateau
#print axioms SP03.Window.Boundary.Step.upper
#print axioms SP03.Window.Boundary.criterion
#print axioms SP03.Window.Boundary.mirror_eight
#print axioms SP03.Window.Boundary.symmetric_seven
#print axioms SP03.Triple.FourSplit.Diagonal.finite_iff
#print axioms SP03.Triple.FourSplit.Diagonal.finite_iff_positive
#print axioms SP03.Triple.FourSplit.Diagonal.lower
#print axioms SP03.Triple.FourSplit.Diagonal.degree_of_positive
#print axioms SP03.Triple.FourSplit.Diagonal.Part.length
#print axioms SP03.Triple.FourSplit.Diagonal.residual_length
#print axioms SP03.Triple.FourSplit.Diagonal.character_count
#print axioms SP03.Triple.FourSplit.Diagonal.reg_loss
#print axioms SP03.Triple.FourSplit.Diagonal.character_763
#print axioms SP03.Triple.FourSplit.Diagonal.generic
#print axioms SP03.Triple.FourSplit.Diagonal.no_equality
#print axioms SP03.Triple.FourSplit.Diagonal.layer_length
#print axioms SP03.Triple.FourSplit.Diagonal.count_points
#print axioms SP03.Triple.FourSplit.Diagonal.singular_count
#print axioms SP03.Triple.FourSplit.Diagonal.exponent
#print axioms SP03.Triple.FourSplit.Diagonal.first_order
#print axioms SP03.Triple.FourSplit.Diagonal.singular_bound
#print axioms SP03.Triple.FourSplit.Diagonal.packet_lower
#print axioms SP03.Triple.FourSplit.Diagonal.packet_budget
#print axioms SP03.Triple.FourSplit.Diagonal.reduced_iff
#print axioms SP03.Triple.FourSplit.Diagonal.sharp
#print axioms SP03.Triple.FourSplit.Diagonal.positive_loss
#print axioms SP03.Series.DiagonalLoss.raise_order
#print axioms SP03.Series.DiagonalLoss.contract
#print axioms SP03.Series.DiagonalLoss.escape_product
#print axioms SP03.Series.DiagonalLoss.bounded_membership
#print axioms SP03.Series.DiagonalLoss.length_le_bounded
#print axioms SP03.Series.DiagonalLoss.bounded_le_length
#print axioms SP03.Series.DiagonalLoss.bounded_length
#print axioms SP03.Series.DiagonalLoss.length_add_poles
#print axioms SP03.Series.DiagonalLoss.perturb
#print axioms SP03.Series.DiagonalLoss.generic_pole
#print axioms SP03.Series.DiagonalLoss.strict_of_pole
#print axioms SP03.Series.DiagonalLoss.equality_iff_integral
#print axioms SP03.Series.DiagonalLoss.loss_eq_poles
#print axioms SP03.Series.DiagonalLoss.loss_iff
#print axioms SP03.Series.DiagonalLoss.pole_consequences
#print axioms SP03.Series.DiagonalLoss.independent_input
#print axioms SP03.Series.DiagonalLoss.any_pole_iff
#print axioms SP03.Series.DiagonalLoss.ray_criterion
#print axioms SP03.Series.DiagonalLoss.count_four
#print axioms SP03.Series.DiagonalLoss.exact_ray
#print axioms SP03.Series.DiagonalLoss.stationary_iff
#print axioms SP03.Series.DiagonalLoss.moving_equiv
#print axioms SP03.Series.DiagonalLoss.length_add_moving
#print axioms SP03.Series.DiagonalLoss.regular_add_poles
#print axioms SP03.Series.DiagonalLoss.strict_regular
#print axioms SP03.Series.DiagonalLoss.reg_bound
#print axioms SP03.Series.DiagonalLoss.rank_four
#print axioms SP03.Series.DiagonalLoss.packet_bound
#print axioms SP03.Series.DiagPole.Pair.metric
#print axioms SP03.Series.DiagPole.Pair.alt
#print axioms SP03.Series.DiagPole.Pair.lag
#print axioms SP03.Series.DiagPole.Pair.eig
#print axioms SP03.Series.DiagPole.Pair.realize
#print axioms SP03.Series.DiagPole.frames
#print axioms SP03.Series.DiagPole.Plan.Y_sp
#print axioms SP03.Series.DiagPole.Plan.T_skew
#print axioms SP03.Series.DiagPole.Frame.critical_pair
#print axioms SP03.Series.DiagPole.Plan.moving
#print axioms SP03.Series.DiagPole.pole
#print axioms SP03.Series.DiagPole.quadratic_escape
#print axioms SP03.Series.DiagPole.not_integral
#print axioms SP03.Series.DiagPole.strict
#print axioms SP03.Series.DiagPole.every_ray
#print axioms SP03.Series.DiagPole.lower_of_large
#print axioms SP03.Series.DiagPole.excludes_763
#print axioms SP03.Series.DiagPole.incompatible
#print axioms SP03.Series.DiagPole.corrected_target
#print axioms SP03.Series.DiagPole.packet_target
#print axioms SP03.Series.DiagPole.regular_gap
#print axioms SP03.Series.DiagPole.rank_four
#print axioms SP03.Series.DiagPole.remainder_bound
#print axioms SP03.Series.DiagPole.remainder_strict
#print axioms SP03.Series.DiagPole.packet_gap
#print axioms SP03.Series.DiagPole.lead_rank
#print axioms SP03.Series.DiagPole.frame_lead
#print axioms SP03.Series.DiagPole.exact_lead
#print axioms SP03.Series.DiagPole.quadratic_leading
#print axioms SP03.Series.DiagPole.from_frame
#print axioms SP03.Series.DiagPole.root_ok
#print axioms SP03.Series.DiagPole.profile
#print axioms SP03.Series.DiagPole.realized_family
#print axioms SP03.Series.DiagPole.realized_point
#print axioms SP03.Series.DiagPole.Realizes.independent
#print axioms SP03.Series.DiagPole.marked_poles
#print axioms SP03.Series.DiagPole.sixteen
#print axioms SP03.Series.DiagPhase.generic
#print axioms SP03.Series.DiagPhase.Data.derivative
#print axioms SP03.Series.DiagPhase.Data.roots
#print axioms SP03.Series.DiagPhase.Data.simple
#print axioms SP03.Series.DiagPhase.Data.regular
#print axioms SP03.Series.DiagPhase.Data.locus_inj
#print axioms SP03.Series.DiagPhase.conic
#print axioms SP03.Series.DiagPhase.xyz_inj
#print axioms SP03.Series.DiagPhase.separate
#print axioms SP03.Series.DiagPhase.fixed_count
#print axioms SP03.Series.DiagPhase.reciprocal
#print axioms SP03.Series.DiagPhase.quarters
#print axioms SP03.Series.DiagPhase.many
#print axioms SP03.Series.DiagPhase.total
#print axioms SP03.Series.DiagPhase.rates
#print axioms SP03.Series.DiagPhase.poles
#print axioms SP03.Series.DiagPhase.gap
#print axioms SP03.Series.DiagPhase.penalty
#print axioms SP03.Series.DiagPhase.regular
#print axioms SP03.Series.DiagPhase.lower
#print axioms SP03.Series.DiagPhase.odd_lower
#print axioms SP03.Series.DiagPhase.all_cases
#print axioms SP03.Series.DiagPhase.thirteenth
#print axioms SP03.Series.DiagPhase.generic_split
#print axioms SP03.Series.DiagPhase.trace_regular
#print axioms SP03.Series.DiagPhase.trace_start
#print axioms SP03.Series.DiagPhase.trace_simple
#print axioms SP03.Series.DiagPhase.exhaust
#print axioms SP03.Series.DiagPhase.eighteen
#print axioms SP03.Series.DiagPhase.dw_balance
#print axioms SP03.Series.DiagPhase.invariant_zero
#print axioms SP03.Series.DiagPhase.not_balanced
#print axioms SP03.Series.DiagPhase.normal_tangent
#print axioms SP03.Series.DiagPhase.data_tangent
#print axioms SP03.Series.DiagPhase.meets
#print axioms SP03.Series.DiagPhase.extra
#print axioms SP03.Series.DiagPhase.finite_at_target
#print axioms SP03.Series.DiagPhase.large_cases
#print axioms SP03.Series.DiagPhase.criterion
#print axioms SP03.Series.DiagPhase.no_base
#print axioms SP03.Series.DiagPhase.test_nonzero
#print axioms SP03.Series.DiagPhase.simultaneous
#print axioms SP03.Series.DiagPhase.transversal
#print axioms SP03.Series.DiagPhase.degree_lower
#print axioms SP03.Series.DiagPhase.sharp
#print axioms SP03.Series.DiagPhase.unique_case
#print axioms SP03.Series.DiagPhase.upper_tests
#print axioms SP03.Series.DiagPhase.equation_iff

#print axioms SP03.CaseFlow.free
#print axioms SP03.CaseFlow.square
#print axioms SP03.CaseFlow.paired
#print axioms SP03.CaseFlow.radical
#print axioms SP03.CaseFlow.jumps_eq
#print axioms SP03.CaseFlow.jumps_perm
#print axioms SP03.CaseFlow.gap_step
#print axioms SP03.CaseFlow.eliminate
#print axioms SP03.CaseFlow.first_step
#print axioms SP03.CaseFlow.contract_eq
#print axioms SP03.Series.DiagPhase.spin_injection
#print axioms SP03.Series.DiagPhase.branch_card
#print axioms SP03.Series.DiagPhase.branch_rates
#print axioms SP03.Series.DiagPhase.exhaustive
#print axioms SP03.Series.DiagPhase.split_ray
#print axioms SP03.Series.DiagPhase.Jet.mul
#print axioms SP03.Series.DiagPhase.small_inverse
#print axioms SP03.Series.DiagPhase.cayley_sp
#print axioms SP03.Series.DiagPhase.curve
#print axioms SP03.Series.DiagPhase.actual
#print axioms SP03.Series.DiagPhase.extract
#print axioms SP03.Series.DiagPhase.available
#print axioms SP03.Series.DiagPhase.jet_through
#print axioms SP03.Series.DiagPhase.through_all
#print axioms SP03.Series.DiagPhase.from_ceiling
#print axioms SP03.Series.DiagPhase.case_thirteen
#print axioms SP03.Series.DiagPhase.ray_complete
#print axioms SP03.FlowFreeBound.realize
#print axioms SP03.FlowFree.At.small
#print axioms SP03.FlowFree.lhs_ok
#print axioms SP03.FlowFree.applyJac_ok
#print axioms SP03.FlowFree.certify
#print axioms SP03.FlowFree.Archive.checked
#print axioms SP03.FlowFree.separated
#print axioms SP03.FlowFree.certified_family
#print axioms SP03.FlowFree.free_orbits
#print axioms SP03.Triple.FourSplit.FlowFreeOrbit.persists
#print axioms SP03.Triple.FourSplit.FlowFreeOrbit.transfer
#print axioms SP03.Triple.FourSplit.FlowFreeOrbit.lower
#print axioms SP03.Triple.FourSplit.FlowOrbit.eight
#print axioms SP03.Triple.FourSplit.FlowOrbit.Asymmetric.twenty
#print axioms SP03.Triple.FourSplit.FlowOrbit.Symmetric.twenty_seven
#print axioms SP03.Series.DiagPhase.PolynomialArc.Ends.independent
#print axioms SP03.Series.DiagPhase.PolynomialArc.transit
#print axioms SP03.Series.DiagPhase.PolynomialArc.loop
#print axioms SP03.Series.DiagPhase.PolynomialArc.interpolate
#print axioms SP03.Series.DiagPhase.PolynomialArc.transverse
#print axioms SP03.Series.DiagPhase.PolynomialArc.through
#print axioms SP03.Series.DiagPhase.PolynomialArc.test_through
#print axioms SP03.Series.DiagPhase.Residual.Test.identity
#print axioms SP03.Series.DiagPhase.Residual.by_det
#print axioms SP03.Series.DiagPhase.Residual.JetTest.valid
#print axioms SP03.Series.DiagPhase.Residual.Approx.seed
#print axioms SP03.Series.DiagPhase.Residual.Certified.seed
#print axioms SP03.Series.DiagPhase.FlowPole.correction
#print axioms SP03.Series.DiagPhase.FlowPole.Chart.seed
#print axioms SP03.Series.DiagPhase.FlowPole.fixed_count
#print axioms SP03.Series.DiagPhase.FlowPole.local_of_charts
#print axioms SP03.Series.DiagPhase.FlowPole.Binary.seed
#print axioms SP03.Series.DiagPhase.FlowPole.Six.all
#print axioms SP03.Series.DiagPhase.FlowPole.moving_of_one
#print axioms SP03.Series.DiagPhase.FlowPole.seven_count
#print axioms SP03.Series.DiagPhase.FlowPole.SevenTests.seeds
#print axioms SP03.Series.DiagPhase.FlowPole.seven_through
#print axioms SP03.Series.DiagPhase.FlowPole.ranks_injective
#print axioms SP03.Series.DiagPhase.FlowPole.centers_ok
#print axioms SP03.CaseFlow.Arrangement.simple_costs
#print axioms SP03.CaseFlow.Arrangement.sum_wall
#print axioms SP03.CaseFlow.Arrangement.value_words
#print axioms SP03.CaseFlow.Arrangement.value_contract
#print axioms SP03.CaseFlow.Arrangement.value_shift
#print axioms SP03.CaseFlow.Arrangement.capacity_words
#print axioms SP03.CaseFlow.Arrangement.capacity_formula
#print axioms SP03.CaseFlow.Arrangement.Chains.cross_factors
#print axioms SP03.CaseFlow.Arrangement.Chains.capacity_run
#print axioms SP03.CaseFlow.Traversal.run_words
#print axioms SP03.CaseFlow.Traversal.run_contract
#print axioms SP03.CaseFlow.Packed.gap
#print axioms SP03.CaseFlow.Packed.normalized
#print axioms SP03.CaseFlow.Packed.on_left
#print axioms SP03.CaseFlow.Packed.on_stop
#print axioms SP03.CaseFlow.Packed.Orbit.weights
#print axioms SP03.CaseFlow.Packed.Record.Ready.total_eq
#print axioms SP03.CaseFlow.Packed.Cover.cell
#print axioms SP03.CaseFlow.Packed.Cover.contract
#print axioms SP03.CaseFlow.Packed.Cover.complete_vertices
#print axioms SP03.CaseFlow.Packed.length_formula
#print axioms SP03.CaseFlow.Packed.regular
#print axioms SP03.CaseFlow.Packed.route_mass
#print axioms SP03.CaseFlow.Packed.exponent_pair
#print axioms SP03.CaseFlow.Packed.pair_cost
#print axioms SP03.CaseFlow.Packed.chart_pair
#print axioms SP03.CaseFlow.Packed.rank_powers
#print axioms SP03.Series.DiagPhase.PolynomialArc.packets
#print axioms SP03.Series.DiagPhase.PolynomialArc.regular_bound
#print axioms SP03.Series.DiagPhase.PolynomialArc.rank_four
#print axioms SP03.Series.DiagPhase.PolynomialArc.odd_bound
#print axioms SP03.Series.DiagPhase.PolynomialArc.sector
#print axioms SP03.Series.DiagPhase.PolynomialArc.at_most_thirteen
#print axioms SP03.Series.DiagPhase.PolynomialArc.window
#print axioms SP03.Series.DiagPhase.PolynomialArc.remaining_cases
#print axioms SP03.Series.DiagPhase.PolynomialArc.complete_iff
#print axioms SP03.Series.DiagPhase.PolynomialArc.from_through
#print axioms SP03.Series.DiagPhase.PolynomialArc.from_tests
#print axioms SP03.Series.DiagPhase.PolynomialArc.thirteen
#print axioms SP03.Series.DiagPhase.PolynomialArc.via_indices
#print axioms SP03.Series.DiagPhase.PolynomialArc.via_uniform
#print axioms SP03.Series.DiagPhase.Residual.CoeffTest.certified
#print axioms SP03.Series.DiagPhase.Residual.CoeffTest.seed
#print axioms SP03.FlowModuli.exact_degree
#print axioms SP03.FlowModuli.one_point
#print axioms SP03.FlowModuli.stein
#print axioms SP03.FlowModuli.pair_exact
#print axioms SP03.FlowModuli.pair
#print axioms SP03.FlowModuli.target
#print axioms SP03.FlowModuli.target_stein
#print axioms SP03.FlowModuli.equation14
#print axioms SP03.FlowModuli.proposed_split
#print axioms SP03.Series.DiagPhase.Residual.CoeffTest.stable
#print axioms SP03.Series.DiagPhase.Residual.Candidates.move
#print axioms SP03.Series.DiagPhase.Residual.Candidates.count
#print axioms SP03.Series.DiagPhase.Residual.single
#print axioms SP03.Series.DiagPhase.Residual.single_complete
#print axioms SP03.Series.DiagPhase.FlowPole.FreeRay.joint
#print axioms SP03.Series.DiagPhase.FlowPole.free_exists
#print axioms SP03.Series.DiagPhase.FlowPole.velocity_conj
#print axioms SP03.Series.DiagPhase.FlowPole.simpleCut_two
#print axioms SP03.Series.DiagPhase.FlowPole.replace_free
#print axioms SP03.Series.DiagPhase.FlowPole.moving_swap
#print axioms SP03.Series.DiagPhase.FlowPole.swappable_exists
#print axioms SP03.Series.DiagPhase.FlowPole.seven_rays
#print axioms SP03.Series.DiagPhase.FlowPole.seven_lower
#print axioms SP03.Series.DiagPhase.FlowPole.seven_degree
#print axioms SP03.Series.DiagPhase.FlowPole.weights
#print axioms SP03.Series.DiagPhase.FlowPole.partial_degree
#print axioms SP03.Series.DiagPhase.FlowPole.one_example
#print axioms SP03.Series.DiagPhase.FlowPole.required_fixed
#print axioms SP03.Series.DiagPhase.FlowPole.required_moving
#print axioms SP03.Series.BoundaryRoute.bracket_ne
#print axioms SP03.Series.BoundaryRoute.double_balance
#print axioms SP03.Series.BoundaryRoute.forced_edge
#print axioms SP03.Series.BoundaryRoute.edge_ne
#print axioms SP03.Series.BoundaryRoute.edge_injective
#print axioms SP03.Series.Jet.expHigh_critical
#print axioms SP03.Series.Jet.expHigh_adjust
#print axioms SP03.Series.Jet.critical_limit_cofinal
#print axioms SP03.Series.Jet.direction
#print axioms SP03.Series.Jet.improve
#print axioms SP03.Series.Jet.assemble_hom
#print axioms SP03.Series.Jet.straighten
#print axioms SP03.Series.Jet.transport
#print axioms SP03.Series.Jet.retract
#print axioms SP03.Series.Jet.correct_critical
#print axioms SP03.Series.Jet.retract_product
#print axioms SP03.Series.Jet.correct_right
#print axioms SP03.Series.Jet.right_iff
#print axioms SP03.Series.Jet.RightFinite.verified
#print axioms SP03.Series.Jet.FiniteJet.verified
#print axioms SP03.Series.Jet.lift_right
#print axioms SP03.Series.Jet.lift_original
#print axioms SP03.Series.Jet.finite_lift
#print axioms SP03.Series.Jet.sizes
#print axioms SP03.Series.Jet.Fixed.exampleOf
#print axioms SP03.Series.Jet.fixed_iff
#print axioms SP03.Series.Jet.exact_ray
#print axioms SP03.Series.Jet.ramified_hit
#print axioms SP03.Series.JetFrame.Plan.moving
#print axioms SP03.Series.JetFrame.normal_pair
#print axioms SP03.Series.JetFrame.canonical_valid
#print axioms SP03.Series.JetFrame.canonical_finite
#print axioms SP03.Series.JetFrame.velocity
#print axioms SP03.Series.JetFrame.conic_realizes
#print axioms SP03.Series.JetFrame.reduced_eq
#print axioms SP03.Series.JetFrame.span
#print axioms SP03.Series.JetFrame.pairing_iff
#print axioms SP03.Series.Jet.action
#print axioms SP03.Series.JetFrame.moving_example
#print axioms SP03.Series.JetSpot.imaginary
#print axioms SP03.Series.JetSpot.joint
#print axioms SP03.Series.JetSpot.both
#print axioms SP03.Series.JetSpot.angular
#print axioms SP03.Series.JetSpot.prepared
#print axioms SP03.Series.Jet.moving
#print axioms SP03.Series.Jet.all_sixteen
#print axioms SP03.Series.Jet.sixteen
#print axioms SP03.Series.Jet.with_regular
#print axioms SP03.Series.Jet.rank_four
#print axioms SP03.Series.Jet.six_degree
#print axioms SP03.Series.JetSpot.residue_root
#print axioms SP03.Series.JetSpot.Safe.lift
#print axioms SP03.Series.JetSpot.safe_angle
#print axioms SP03.Series.JetSpot.check_all
#print axioms SP03.Series.JetSpot.eight
#print axioms SP03.Series.JetFrame.curve
#print axioms SP03.Series.Jet.second_action
#print axioms SP03.Series.JetFrame.spin_solve
#print axioms SP03.Series.JetFrame.spin_velocity
#print axioms SP03.Series.JetSpot.Station.hit
#print axioms SP03.Series.Jet.half_count
#print axioms SP03.Series.Jet.stationary
#print axioms SP03.Series.Jet.stationary_poles
#print axioms SP03.Series.Jet.regular_stationary
#print axioms SP03.Series.Jet.degree_stationary
#print axioms SP03.Series.Jet.odd_stationary
#print axioms SP03.Series.Jet.sector_stationary
#print axioms SP03.Series.JetSpot.mark_units
#print axioms SP03.Series.JetSpot.mark_zero
#print axioms SP03.Series.JetFrame.cube
#print axioms SP03.Series.JetFrame.mark_solve
#print axioms SP03.Series.JetFrame.third_hit
#print axioms SP03.Series.JetMark.marked_pole
#print axioms SP03.Series.Jet.Mixed.marks_count
#print axioms SP03.Series.Jet.Mixed.all_count
#print axioms SP03.Series.Jet.regular_marked
#print axioms SP03.Series.Jet.degree_marked
#print axioms SP03.Series.Jet.odd_marked
#print axioms SP03.Series.Jet.sector_marked
#print axioms SP03.Series.Jet.cases_marked
#print axioms SP03.Series.Jet.window_marked
#print axioms SP03.Series.JetFrame.Plan.shifted_critical
#print axioms SP03.Series.JetFrame.trace_solve
#print axioms SP03.Series.JetFrame.trace_left
#print axioms SP03.Series.JetFrame.trace_shell
#print axioms SP03.Series.JetFrame.TraceFlow.solve
#print axioms SP03.Series.JetSpot.trace_identities
#print axioms SP03.Series.JetSpot.Trace.checks
#print axioms SP03.Series.JetSpot.Trace.four
#print axioms SP03.Series.JetFrame.trace_hit
#print axioms SP03.Series.JetSpot.Trace.Contact.hit
#print axioms SP03.Series.Jet.Combined.count
#print axioms SP03.Series.Jet.all_poles
#print axioms SP03.Series.Jet.regular_and_poles
#print axioms SP03.Series.Jet.degree_lower
#print axioms SP03.Series.Jet.odd_lower
#print axioms SP03.Series.Jet.case_index
#print axioms SP03.Series.Jet.case_thirteen
#print axioms SP03.Series.Jet.sector_lower
#print axioms SP03.Series.Jet.first_escape
#print axioms SP03.Series.Jet.escape_lower
#print axioms SP03.Series.Jet.budget
#print axioms SP03.Series.Jet.centre_lower
#print axioms SP03.Series.Jet.index_lower
#print axioms SP03.Series.Jet.exact_iff_ceiling
#print axioms SP03.Series.Jet.equation_iff
#print axioms SP03.Series.Jet.odd_iff
#print axioms SP03.Series.Jet.exact_iff_central
#print axioms SP03.Series.Jet.from_ceiling
#print axioms SP03.Series.Jet.residual
#print axioms SP03.Series.PoleVariation.fixed_of_orthogonal
#print axioms SP03.Series.PoleVariation.stable
#print axioms SP03.Series.PoleVariation.invariant
#print axioms SP03.Series.PoleVariation.supplies
#print axioms SP03.Series.PoleVariation.full_velocity
#print axioms SP03.Series.PoleVariation.through
#print axioms SP03.Series.PoleVariation.ready
#print axioms SP03.Series.PoleVariation.Ready.independent
#print axioms SP03.Series.PoleVariation.free_start
#print axioms SP03.Series.PoleVariation.probe
#print axioms SP03.Series.PoleVariation.cost_first
#print axioms SP03.Series.PoleVariation.cost_zero
#print axioms SP03.Series.PoleVariation.compare_counts
#print axioms SP03.Series.PoleVariation.negativeProfile_count
#print axioms SP03.Series.PoleVariation.multiplicity_difference
#print axioms SP03.Series.PoleVariation.compare_profiles
#print axioms SP03.Series.PoleVariation.reading_order
#print axioms SP03.Series.PoleVariation.reading_rigid
#print axioms SP03.Series.PoleVariation.fixed_product
#print axioms SP03.Series.PoleVariation.CutProduct.uniform_product
#print axioms SP03.Series.PoleVariation.product_form
#print axioms SP03.Series.PoleVariation.slope
#print axioms SP03.Series.PoleVariation.slope_auto
#print axioms SP03.Series.PoleVariation.substitute
#print axioms SP03.Series.PoleVariation.rigid_drive
#print axioms SP03.Series.PoleVariation.cutoff
#print axioms SP03.Series.PoleVariation.cutoff_equal
#print axioms SP03.Series.PoleVariation.all_orders
#print axioms SP03.Series.PoleVariation.preserved
#print axioms SP03.Series.PoleVariation.through_every
#print axioms SP03.Series.PoleVariation.singular_gap
#print axioms SP03.Series.PoleVariation.thirteen_iff
#print axioms SP03.Series.PoleVariation.polar_test
#print axioms SP03.Series.PoleVariation.chart_case
#print axioms SP03.Series.PoleVariation.chart_equation

-- The symmetric count and its consequences.
#check SP03.generic_count_four
#check SP03.rank_four_centres_sum
#check SP03.q_three
#check SP03.equation_14_6
#check SP03.index_difference
#check SP03.sp03_counterexample
#check SP03.Series.Jet.regular_exact
#check SP03.Series.Jet.poles_exact
#check SP03.Series.Jet.case_thirteen_of_finite

#print axioms SP03.generic_count_four
#print axioms SP03.rank_four_centres_sum
#print axioms SP03.q_three
#print axioms SP03.equation_14_6
#print axioms SP03.index_difference
#print axioms SP03.sp03_counterexample
#print axioms SP03.Series.Jet.regular_exact
#print axioms SP03.Series.Jet.poles_exact
#print axioms SP03.Series.Jet.case_thirteen_of_finite
