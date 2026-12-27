module
import RA18
open Lean
run_cmd do
  let env ← getEnv
  let mut n : Nat := 0
  let mut d : Nat := 0
  for m in env.header.moduleNames, data in env.header.moduleData do
    if (`RA18).isPrefixOf m then
      n := n + 1
      for name in data.constNames do
        d := d + 1
        let ax ← collectAxioms name
        unless ax.all (fun a => #[`Classical.choice, `propext, `Quot.sound].contains a) do
          throwError "Unexpected dependency in {m}, {name}: {ax}"
  unless n ≥ 479 do throwError "Incomplete import"
  logInfo m!"RA18 audit passed for {d} declarations from {n} modules."
