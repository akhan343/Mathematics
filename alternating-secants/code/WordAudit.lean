import TR31.WordEncoding
import TR31.WordIntervals
import TR31.WordSix
import TR31.CubeCell

open Lean
run_cmd do
  let env ← getEnv
  for m in env.header.moduleNames, data in env.header.moduleData do
    if [`TR31.Word,`TR31.WordCubic,`TR31.WordDirect,`TR31.WordIntervals,`TR31.WordEncoding,`TR31.WordSix,`TR31.CubeCell].contains m then
      logInfo m!"module {m} total {data.constNames.size}"
      for n in data.constNames do
        let axs ← collectAxioms n
        if m == `TR31.WordEncoding then logInfo m!"{n} {axs}"
        unless axs.all (fun a => #[`Classical.choice, `propext, `Quot.sound].contains a) do
          logError m!"unexpected axioms for {n} {axs}"
