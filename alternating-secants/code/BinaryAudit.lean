import TR31.BinaryProposal

open Lean
run_cmd do
  let env ← getEnv
  for m in env.header.moduleNames, data in env.header.moduleData do
    if [`TR31.BinaryLeaf,`TR31.BinaryEval,`TR31.BinarySound,`TR31.BinaryProposal].contains m then
      logInfo m!"module {m} total {data.constNames.size}"
      for n in data.constNames do
        let axs ← collectAxioms n
        if m == `TR31.BinaryProposal then logInfo m!"{n} {axs}"
        unless axs.all (fun a => #[`Classical.choice, `propext, `Quot.sound].contains a) do
          logError m!"unexpected axioms for {n} {axs}"
