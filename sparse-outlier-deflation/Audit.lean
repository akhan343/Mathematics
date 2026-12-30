import KE01

#print axioms KE01.Cubic.sparse_solver
#print axioms KE01.deflated_solve
#print axioms KE01.endpoint_bound
#print axioms KE01.last_transition
#print axioms KE01.MaskBarrier.block_family
#print axioms KE01.Stack.estimate_failure
#print axioms KE01.TracePower.Rates.ridge_sampling
#print axioms KE01.TracePower.Rates.unit_mean
#print axioms KE01.Stack.fair_overlap
#print axioms KE01.Stack.scheduled_bound
#print axioms KE01.Stack.expected_entries
#print axioms KE01.Stack.final_counts
#print axioms KE01.ChainCost.chain_regime

#print axioms KE01.Cubic.graph_solver
#print axioms KE01.Peel.auto_plan
#print axioms KE01.Peel.plan_test
#print axioms KE01.Cubic.layered_spec
#print axioms KE01.TracePower.sample_step
#print axioms KE01.TracePower.probe_bits
#print axioms KE01.TracePower.joint_step
#print axioms KE01.TracePower.Rates.edge
#print axioms KE01.Power.normalize
#print axioms KE01.Power.trial_bounds
#print axioms KE01.Power.trial_failure
#print axioms KE01.Power.final_residual
#print axioms KE01.Power.success_union
#print axioms KE01.Switch.both_quarter
#print axioms KE01.Switch.switch_kernel

#print axioms KE01.Refine.accurate
#print axioms KE01.Refine.of_comparison
#print axioms KE01.Refine.kernel_spec
#print axioms KE01.Refine.kernel_cost
#print axioms KE01.Recursive.descend_accurate
#print axioms KE01.Recursive.Ladder.Good.raw_correct
#print axioms KE01.Recursive.Ladder.edges
#print axioms KE01.Recursive.Ladder.valid
#print axioms KE01.Recursive.trial_result
#print axioms KE01.Recursive.answer_correct
#print axioms KE01.Schedule.input_regime

#print axioms KE01.TracePower.Trial.probability
#print axioms KE01.TracePower.Trial.execute
#print axioms KE01.TracePower.Trial.Valid.raw_work
#print axioms KE01.TracePower.Input.randomized
#print axioms KE01.TracePower.sparse_success
#print axioms KE01.TracePower.Input.all_paths
#print axioms KE01.TracePower.sparse_metered
#print axioms KE01.TracePower.sparse_uniform
#print axioms KE01.TracePower.sparse_cubic
#print axioms KE01.Schedule.probe_pair_spec
#print axioms KE01.Schedule.estimates_rates
#print axioms KE01.Schedule.construct_spec
#print axioms KE01.Schedule.globalWork
#print axioms KE01.Spd.spd_bound
#print axioms KE01.Spd.chain_solve
#print axioms KE01.Spd.raised_trial
#print axioms KE01.Spd.terminal_bounds
#print axioms KE01.Spd.charge_target
#print axioms KE01.Spd.charge_all
#print axioms KE01.Spd.power_success
#print axioms KE01.Spd.input_target
#print axioms KE01.Spd.prefix_bound

#print axioms KE01.Schedule.phase_ceiling
#print axioms KE01.Schedule.envelope_total

#print axioms KE01.TracePower.Wedges.samples
#print axioms KE01.TracePower.Wedges.assemble_compact
#print axioms KE01.FastEmbed.success
#print axioms KE01.PowerCore.frame
#print axioms KE01.PowerApply.boosted_work
#print axioms KE01.PowerApply.tape_success
#print axioms KE01.TracePower.Early.Params.solve_correct
#print axioms KE01.TracePower.Early.Params.charge_bound
#print axioms KE01.TracePower.Input.filtered_cost
#print axioms KE01.TracePower.Input.filtered_success
#print axioms KE01.Baseline.holden_uniform
#print axioms KE01.Baseline.fallback
#print axioms KE01.TracePower.hybrid_checked
#print axioms KE01.TracePower.cubicConstant_pos
#print axioms KE01.TracePower.sparse_filtered
#print axioms KE01.Coordinates.filtered

#print axioms KE01.TracePower.Wedges.aggregate
#print axioms KE01.TracePower.Wedges.visits

/-! Run after lake build. Check all imported project declarations, including
private lemmas and generated declarations, for unexpected axiom dependencies. -/
open Lean

run_cmd do
  let env ← getEnv
  let mut modules : Nat := 0
  let mut declarations : Nat := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`KE01).isPrefixOf mod then
      modules := modules + 1
      for name in data.constNames do
        declarations := declarations + 1
        let axs ← collectAxioms name
        unless axs.all (fun a => #[`Classical.choice, `propext, `Quot.sound].contains a) do
          throwError "Unexpected axioms in {mod}, {name}: {axs}"
  logInfo m!"Checked {declarations} declarations in {modules} project modules."

#print axioms KE01.Arithmetic.Example.cubic
#print axioms KE01.Fast.invert_spec
#print axioms KE01.Radix.build_spec
#print axioms KE01.TracePower.Packing.solve_draw
#print axioms KE01.TracePower.PackedOuter.coordinate_packed
#print axioms KE01.packed_spec
#print axioms KE01.sparse_outlier_deflation
#print axioms KE01.Implementation.trial_clocks
#print axioms KE01.Implementation.scaleInput_spec
#print axioms KE01.TracePower.PackedOuter.coordinate_fair
#print axioms KE01.Quadratic.ideal_spec
#print axioms KE01.Quadratic.invert_spec
#print axioms KE01.Quadratic.approx_action
#print axioms KE01.Quadratic.contract
#print axioms KE01.uniformConstant_pos
#print axioms KE01.quadratic_solver
#print axioms KE01.KE_01
