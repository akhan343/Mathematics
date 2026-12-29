import TR31.FourChain
import TR31.Layered
import TR31.Compact
import TR31.CompactExtra
import TR31.MiddleFive

/- Audit of the transfer, layer, compact and quintic components.
The assumptions on ordinary smaller-dimensional ranks and geometric rules
are visible in the statements. The full assembly discharges them separately. -/
#print TR31.Forest.Prior
#print TR31.Forest.Rules
#print TR31.Forest.Extra
#print TR31.Forest.Goal
#print TR31.Transfer.FourNeeds
#check TR31.Transfer.four_chain
#check TR31.Opening.sound
#check TR31.Layered.cover
#check TR31.Forest.fastCheck_eq
#check TR31.Compact.standard
#check TR31.CompactExtra.standard
#check TR31.MiddleFive.all
#print axioms TR31.Transfer.four_chain
#print axioms TR31.Opening.sound
#print axioms TR31.Layered.cover
#print axioms TR31.Forest.fastCheck_eq
#print axioms TR31.Compact.standard
#print axioms TR31.CompactExtra.standard
#print axioms TR31.MiddleFive.all

open Lean
run_cmd do
  let env ← getEnv
  let components := ["TR31.FourChain", "TR31.Layer", "TR31.Opening",
    "TR31.Forest", "TR31.MiddleFive", "TR31.Compact"]
  for m in env.header.moduleNames, data in env.header.moduleData do
    if components.any (fun s => m.toString.startsWith s) then
      logInfo m!"module {m} total {data.constNames.size}"
      for n in data.constNames do
        let axs ← collectAxioms n
        unless axs.all (fun a => #[`Classical.choice, `propext, `Quot.sound].contains a) do
          logError m!"unexpected axioms for {n} {axs}"
