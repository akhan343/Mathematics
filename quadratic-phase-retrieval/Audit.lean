import FR11

/-! Run after lake build. Check all imported project declarations, including
private lemmas and generated declarations, for unexpected axiom dependencies. -/
open Lean

run_cmd do
  let env ← getEnv
  let mut modules : Nat := 0
  let mut declarations : Nat := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`FR11).isPrefixOf mod then
      modules := modules + 1
      for name in data.constNames do
        declarations := declarations + 1
        let axs ← collectAxioms name
        unless axs.all (fun a => #[`Classical.choice, `propext, `Quot.sound].contains a) do
          throwError "Unexpected axioms in {mod}, {name}: {axs}"
  logInfo m!"Checked {declarations} declarations in {modules} project modules."

#print axioms FR11.retrieves_iff_kernel
#print axioms FR11.differenceCone_rank
#print axioms FR11.differenceCone_iff_inertia
#print axioms FR11.retrieves_iff_inertia
#print axioms FR11.retrieves_iff_nonsingular
#print axioms FR11.matrices_retrieves
#print axioms FR11.minimum_feasible
#print axioms FR11.feasible_iff
#print axioms FR11.minimum_mono
#print axioms FR11.lower_real
#print axioms FR11.lower_complex
#print axioms FR11.complex_upper
#print axioms FR11.complex_even_upper
#print axioms FR11.Fan.exact_power
#print axioms FR11.Fan.exact_power_extra
#print axioms FR11.Fan.seven_lower
#print axioms FR11.Fan.eight_lower
#print axioms FR11.Fan.rectangle_rank
#print axioms FR11.Fan.common_kernel_bound
#print axioms FR11.real_initial
#print axioms FR11.complex_initial
#print axioms FR11.real_improved
#print axioms FR11.real_seven_eight
#print axioms FR11.real_eleven_twelve
#print axioms FR11.Certificate.Valid.identity
#print axioms FR11.Eight.hermitian
#print axioms FR11.Eight.retrieves
#print axioms FR11.Eight.separation
#print axioms FR11.Eight.lower_sharp
#print axioms FR11.Eight.radius
#print axioms FR11.Eight.gram
#print axioms FR11.Eight.has_leading
#print axioms FR11.Eight.nearest
#print axioms FR11.Eight.noisy
#print axioms FR11.Eight.exact_recovery
#print axioms FR11.Eight.all_positive
#print axioms FR11.Eight.definite_retrieves
#print axioms FR11.Seven.retrieves
#print axioms FR11.Seven.separation
#print axioms FR11.Seven.definite_retrieves
#print axioms FR11.Seven.all_positive
#print axioms FR11.RationalMap.seven_space
#print axioms FR11.RationalMap.seven_tangent
#print axioms FR11.RationalMap.multiples
#print axioms FR11.Hopf.Four.eight_retrieves
#print axioms FR11.Hopf.Four.seven_retrieves
#print axioms FR11.Hopf.Four.entries
#print axioms FR11.Hopf.Four.entries_seven
#print axioms FR11.Hopf.three_rows_fail
#print axioms FR11.Hopf.Generic.too_few
#print axioms FR11.Hopf.Generic.retrieves
#print axioms FR11.Hopf.Generic.upper
#print axioms FR11.Hopf.Generic.upper_prev
#print axioms FR11.Hopf.Generic.positive
#print axioms FR11.Hopf.Generic.positive_prev
#print axioms FR11.Colbrook.margin
#print axioms FR11.Colbrook.retrieves
#print axioms FR11.Colbrook.retrieves8
#print axioms FR11.Colbrook.hyperplane_exact
#print axioms FR11.Colbrook.extra_exact
#print axioms FR11.Products.split_obstruction
#print axioms FR11.Products.real_hyperplane_obstruction
#print axioms FR11.Products.extra_obstruction
#print axioms FR11.Quintic.eleven
#print axioms FR11.Quintic.twelve
#print axioms FR11.Pauli.complex_four_le
#print axioms FR11.no_nine_complex_four
#print axioms FR11.complex_four
#print axioms FR11.Stability.normalized_retrieves
#print axioms FR11.Stability.normalized_identity
#print axioms FR11.Stability.normalized_optimal
#print axioms FR11.Stability.has_leading
#print axioms FR11.Stability.nearest
#print axioms FR11.Stability.noisy
#print axioms FR11.Stability.exact_recovery
#print axioms FR11.Stability.stable_retrieval_iff
#print axioms FR11.Stability.profile_optimal
#print axioms FR11.RealStability.stable_retrieval_iff
#print axioms FR11.RealStability.bilinear_iff_count
#print axioms FR11.RealStability.profile_optimal
#print axioms FR11.lower_odd
#print axioms FR11.Fan.combinations_bound
#print axioms FR11.Fan.rank_budget
#print axioms FR11.Fan.recursive_bound
#print axioms FR11.Fan.oneRank_exact
#print axioms FR11.Fan.seven_sharp
#print axioms FR11.Fan.eleven_sharp
#print axioms FR11.Fan.triple_full
#print axioms FR11.Fan.triple_hyperplane
#print axioms FR11.Fan.triple_seven
#print axioms FR11.Fan.triple_eight
#print axioms FR11.Fan.rectangle_onto
#print axioms FR11.Fan.compression_lower
#print axioms FR11.Fan.indefinite_three_seven
#print axioms FR11.Fan.reflection_exact
#print axioms FR11.Fan.reflection_seven
#print axioms FR11.Fan.PairSign.sharp
#print axioms FR11.Rotation.lower
#print axioms FR11.Rotation.finite
#print axioms FR11.Rotation.Example.sharp
#print axioms FR11.Rotation.Example.retrieves
#print axioms FR11.Rotation.Example.coefficients
#print axioms FR11.Rotation.Example.bounded
#print axioms FR11.Rotation.nilpotent_lower
#print axioms FR11.Hopf.Generic.explicit_independent
#print axioms FR11.Hopf.Generic.explicit_retrieves
#print axioms FR11.Hopf.Generic.explicit_specialization
#print axioms FR11.Integral.test
#print axioms FR11.Integral.isOpen_retrieves
#print axioms FR11.Integral.feasible_iff_integer
#print axioms FR11.Integral.integers
#print axioms FR11.Grid.Passes.gain
#print axioms FR11.Grid.finite_grid
#print axioms FR11.Grid.verify_iff
#print axioms FR11.Grid.criterion
#print axioms FR11.RealStability.margin_deficit
#print axioms FR11.RealStability.minimax
#print axioms FR11.RealStability.Middle.profile_optimal
#print axioms FR11.RealStability.Lifted.profile_optimal
#print axioms FR11.Stability.minimax
#print axioms FR11.Rotation.Example.entries
#print axioms FR11.Rotation.span_lower
#print axioms FR11.Fan.opposite_edges
#print axioms FR11.SignCube.lower
