import AC11
open Lean AC11

#print Krauter
#print positiveValues
#print per
#print expQ
#print q
#print level
#print Sign
#check rook_formula
#check minimum_iff
#check lower_bound
#check normalized_parity
#check odd_matching
#check matching_completion
#check pairing_criterion
#check paired_completion
#check table_limit
#check lift_regular
#check lift_boundary
#check Path.even_upper
#check Seed.attach_sign
#check Seed.attach_per
#check Seed.transfer
#check Seed.upper7
#check Seed.upper15
#check Seed.minimum15
#check Grouped.certify
#check Grouped.correct
#check Small.through15
#check Seed.upper31
#print axioms AC11.divisibility
#print axioms AC11.boundary_sharp
#print axioms AC11.odd_matching
#print axioms AC11.matching_completion
#print axioms AC11.pairing_criterion
#print axioms AC11.paired_completion
#print axioms AC11.table_limit
#print axioms AC11.lift_boundary
#print axioms AC11.lift_regular
#print axioms AC11.Path.signed
#print axioms AC11.Path.path_per
#print axioms AC11.Path.even_upper
#print axioms AC11.Small.n9
#print axioms AC11.Small.through15
#print axioms AC11.Seed.attach_per
#print axioms AC11.Seed.transfer
#print axioms AC11.Seed.upper7
#print axioms AC11.Seed.upper15
#print axioms AC11.Seed.minimum15
#print axioms AC11.Seed.upper31

run_cmd do
  let env ← getEnv
  let mut modules : Nat := 0
  let mut declarations : Nat := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`AC11).isPrefixOf mod then
      modules := modules + 1
      for name in data.constNames do
        declarations := declarations + 1
        let axs ← collectAxioms name
        unless axs.all (fun a => #[`Classical.choice, `propext, `Quot.sound].contains a) do
          throwError "Unexpected axioms in {mod}, {name}: {axs}"
  if modules < 20 then throwError "AC11 imports incomplete"
  logInfo m!"Checked {declarations} declarations in {modules} AC11 modules."
