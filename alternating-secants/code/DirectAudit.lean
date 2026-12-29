import TR31.DirectEncoding
import TR31.DirectProof
import TR31.FourBlockStep
import TR31.FourBlockAllow

open Lean
run_cmd do
  let env ← getEnv
  for m in env.header.moduleNames, data in env.header.moduleData do
    if [`TR31.NodeTangent,`TR31.BinaryGood,`TR31.BinaryDual,`TR31.BinaryBatch,
        `TR31.DirectEncoding,`TR31.DirectProof,`TR31.OrbitPromote,`TR31.NodePromoteBasic,
        `TR31.NodePromoteCheck,`TR31.NodePromote,`TR31.FourBlockCheck,`TR31.FourBlockMasks,
        `TR31.FourBlockStop,`TR31.FourBlockStep,`TR31.FourBlockAllow].contains m then
      logInfo m!"module {m} total {data.constNames.size}"
      for n in data.constNames do
        let axs ← collectAxioms n
        if m == `TR31.DirectEncoding then logInfo m!"{n} {axs}"
        unless axs.all (fun a => #[`Classical.choice, `propext, `Quot.sound].contains a) do
          logError m!"unexpected axioms for {n} {axs}"
