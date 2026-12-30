import KE01.Base
import KE01.ChainCost
import KE01.ConjugateGradient
import KE01.Deflation
import KE01.Dual
import KE01.Endpoint
import KE01.Imports
import KE01.Invert
import KE01.Kernel
import KE01.Layers
import KE01.Mask
import KE01.MaskBarrier
import KE01.Reference
import KE01.Result
import KE01.Select
import KE01.Spectrum
import KE01.Stack
import KE01.StackApplications
import KE01.StackCount
import KE01.StackLeverage
import KE01.StackMoments
import KE01.StackProbe
import KE01.StackSampler
import KE01.Tail
import KE01.Trim
import KE01.Uniform
import KE01.Woodbury
#print axioms KE01.MaskBarrier.block_family
#print axioms KE01.Cubic.sparse_solver
#print axioms KE01.Cubic.reference_spec
#print axioms KE01.Cubic.pivot
#print axioms KE01.Cubic.gram_spec
#print axioms KE01.Cubic.doubling_spec
#print axioms KE01.Stack.estimate_failure
#print axioms KE01.Stack.probability_window
#print axioms KE01.Stack.perturbation
#print axioms KE01.Stack.energy_error
#print axioms KE01.deflated_solve
#print axioms KE01.dense_branch
#print axioms KE01.Cubic.invert_correct
#print axioms KE01.woodbury_apply
#print axioms KE01.solve_ops
#print axioms KE01.endpoint_structure
#print axioms KE01.endpoint_bound
#print axioms KE01.last_transition
#print axioms KE01.Stack.primal19
#print axioms KE01.Stack.dual
#print axioms KE01.Stack.expected_entries
#print axioms KE01.Stack.interior_columns
#print axioms KE01.Stack.final_counts
#print axioms KE01.Stack.History.weight_moment
#print axioms KE01.Stack.scheduled_bound
#print axioms KE01.Stack.block_failure
#print axioms KE01.Stack.fair_overlap
#print axioms KE01.ChainCost.chain_regime

open Lean

run_cmd do
  let env ← getEnv
  let mut modules : Nat := 0
  let mut declarations : Nat := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`KE01).isPrefixOf mod then
      modules := modules + 1
      logInfo m!"Checking {mod}"
      for name in data.constNames do
        declarations := declarations + 1
        let axs ← collectAxioms name
        unless axs.all (fun a => #[`Classical.choice, `propext, `Quot.sound].contains a) do
          throwError "Unexpected axioms in {mod}, {name}: {axs}"
  logInfo m!"Checked {declarations} declarations in {modules} project modules."
