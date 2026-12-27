import Transfer

/-! Check all declarations of each imported MF25, Transfer or
monograph module. Also display the public statements of interest. -/
#print MF25.Covered
#print MF25.d
#check MF25.chart_eq
#check MF25.d_eq_XuWang
#check MF25.deficit_theta
#check MF25.deficit_nat_theta
#check MF25.deficit_equivalent
#check MF25.deficit_sandwich
#check MF25.Retune.floor_construction
#check MF25.Retune.refined_deficit
#check MF25.Retune.deficit_le_leading_add_ten
#check MF25.sharp_separation
#check MF25.upper_ten
#check MF25.first_six_values
#check MF25.six_values
#check MF25.QE.eval_program
#check MF25.QE.eval_attained
#check MF25.QE.covers_iff
#check MF25.QE.formula_eq_d
#check MF25.QE.sumFormula_eq_d
#check MF25.QE.Compact.saved
#check MF25.QE.Compact.universal
#check MF25.QE.Compact.compute_eq
#check MF25.QE.Three.bit_iff
#check MF25.QE.Three.value
#check MF25.upper_eight
#check MF25.upper_nine
#check MF25.upper_from_eight
#check MF25.separation_from_eight
#check MF25.Covered.add
#check MF25.superadditive
#check MF25.step_lower
#check MF25.strict_d
#check MF25.QE.sixth_eq
#check MF25.QE.recurrence_eq_d
#print axioms MF25.d_eq_XuWang
#print axioms MF25.deficit_theta
#print axioms MF25.deficit_nat_theta
#print axioms MF25.deficit_equivalent
#print axioms MF25.deficit_sandwich
#print axioms MF25.Retune.floor_construction
#print axioms MF25.Retune.refined_deficit
#print axioms MF25.Retune.deficit_le_leading_add_ten
#print axioms MF25.sharp_separation
#print axioms MF25.upper_ten
#print axioms MF25.first_six_values
#print axioms MF25.six_values
#print axioms MF25.QE.eval_program
#print axioms MF25.QE.eval_attained
#print axioms MF25.QE.covers_iff
#print axioms MF25.QE.formula_eq_d
#print axioms MF25.QE.sumFormula_eq_d
#print axioms MF25.QE.Compact.saved
#print axioms MF25.QE.Compact.universal
#print axioms MF25.QE.Compact.compute_eq
#print axioms MF25.QE.Three.bit_iff
#print axioms MF25.QE.Three.value
#print axioms MF25.upper_eight
#print axioms MF25.upper_nine
#print axioms MF25.upper_from_eight
#print axioms MF25.separation_from_eight
#print axioms MF25.Covered.add
#print axioms MF25.superadditive
#print axioms MF25.step_lower
#print axioms MF25.strict_d
#print axioms MF25.QE.sixth_eq
#print axioms MF25.QE.recurrence_eq_d

open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let names := #[`MF25,`Transfer,`BudgetAsymptotics,`Connections,`CutRanks,
    `KhanBounds,`KhanSieve,`MatrixCertificates,`Packing,`Pools,`ReverseBounds,
    `SharpLimits,`Specialization,`TaperedConstruction,`Variations]
  let env ← getEnv
  let mut modules : Nat := 0
  let mut declarations : Nat := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if names.contains mod.getRoot then
      modules := modules + 1
      for name in data.constNames do
        declarations := declarations + 1
        let axs ← collectAxioms name
        unless axs.all (fun a => #[`Classical.choice,`propext,`Quot.sound].contains a) do
          throwError "Unexpected axioms in {mod}, {name}: {axs}"
  logInfo m!"Checked {declarations} declarations in {modules} project and monograph modules."
