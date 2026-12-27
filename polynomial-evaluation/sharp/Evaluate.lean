import Transfer.Recursion
import Transfer.Sum

/-! A CLI for the total functions. Evaluation can require prohibitive
resources even at small budgets. See README.md before running. -/
open MF25.QE

private def usage : IO UInt32 := do
  IO.eprintln "Usage: lake env lean --run Evaluate.lean M [recurrence|compact|sum|direct]"
  IO.eprintln "       lake env lean --run Evaluate.lean M check R"
  return 2

def main (args : List String) : IO UInt32 := do
  let raw :: rest := args | return ← usage
  let some m := raw.toNat? | return ← usage
  match rest with
  | [] | ["recurrence"] => IO.println (recurrence m)
  | ["compact"] => IO.println (Compact.compute m)
  | ["sum"] => IO.println (sumFormula m)
  | ["direct"] => IO.println (formula m)
  | ["check", deg] =>
    let some r := deg.toNat? | return ← usage
    IO.println (Compact.check m r)
  | _ => return ← usage
  return 0
