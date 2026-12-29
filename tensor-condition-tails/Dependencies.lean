import TR05

/-! Independent of collectAxioms. Export the actual kernel constant graph
reachable from the printed theorem list, including proof terms. -/
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let kenv := env.checked.get
  let list ← IO.FS.readFile "Audit.lean"
  let mut todo : Array Name := #[]
  for s in list.splitOn "\n" do
    if s.startsWith "#print axioms " then
      todo := todo.push ((s.drop 14).toString.toName)
  let num := todo.size
  let mut seen : Std.HashSet Name := {}
  let out ← IO.FS.Handle.mk ".lake/tr05-dependencies.jsonl" .write
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some info := kenv.find? n | throwError "Missing constant {n}"
    let deps := info.getUsedConstantsAsSet.toArray
    todo := todo ++ deps
    let m := match env.getModuleIdxFor? n with
      | some idx => toString env.header.moduleNames[idx.toNat]!
      | none => "(kernel)"
    let ax := match info with
      | .axiomInfo _ => true
      | _ => false
    if ax && ! #[`propext, `Classical.choice, `Quot.sound].contains n then
      throwError "Unexpected axiom {n}"
    let row := Json.arr #[toJson n.toString, toJson m, toJson ax, toJson (deps.map toString)]
    out.putStrLn row.compress
  out.flush
  logInfo m!"Traversed {seen.size} kernel constants from {num} theorem roots."
