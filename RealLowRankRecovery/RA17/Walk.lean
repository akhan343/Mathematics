import RA17

/-! Traverse proof terms and types directly. Compare with the separate
collectAxioms test in Audit.lean. This file uses a non-module import to
allow inspection of private declarations in imported modules.

The numeric identifier is the zero-based row after the header, with
the classification theorem first, followed by all other project declarations. Each row in adjacency.tsv gives the identifiers
of all direct dependencies of that declaration. Constructor loops from
Lean.ConstantInfo.getUsedConstantsAsSet are retained.
-/
open Lean

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let f ← IO.FS.Handle.mk "logs/reachable.tsv" .write
  let graph ← IO.FS.Handle.mk "logs/adjacency.tsv" .write
  f.putStrLn "module\tdeclaration\tdirect dependency count\tkind"
  graph.putStrLn "id\tdirect dependency ids"
  let root := `RA17.classification
  let mut ids : Std.HashMap Name Nat := {}
  ids := ids.insert root 0
  let mut queue := #[root]
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`RA17).isPrefixOf mod then
      for c in data.constNames do
        if !ids.contains c then
          ids := ids.insert c queue.size
          queue := queue.push c
  let mut cursor := 0
  let mut axs : NameSet := {}
  let mut localCount : Nat := 0
  let mut edges : Nat := 0
  while cursor < queue.size do
    let c := queue[cursor]!
    let some info := env.find? c | throwError "Missing dependency {c}"
    let mut kind := "declaration"
    if let .axiomInfo _ := info then
      axs := axs.insert c
      kind := "axiom"
      unless #[`Classical.choice,`propext,`Quot.sound].contains c do
        throwError "Unexpected reachable axiom {c}"
    let some i := env.getModuleIdxFor? c | throwError "Missing module for {c}"
    let m := env.header.moduleNames[i.toNat]!
    if (`RA17).isPrefixOf m then localCount := localCount + 1
    let deps := info.getUsedConstantsAsSet.toArray
    edges := edges + deps.size
    f.putStrLn s!"{m}\t{c}\t{deps.size}\t{kind}"
    let mut row : Array String := #[]
    for a in deps do
      if !ids.contains a then
        ids := ids.insert a queue.size
        queue := queue.push a
      row := row.push (toString ids[a]!)
    graph.putStrLn s!"{cursor}\t{String.intercalate "," row.toList}"
    cursor := cursor + 1
  f.flush
  graph.flush
  logInfo m!"Transitive closure of all project declarations has {queue.size} declarations, including {localCount} in RA17."
  logInfo m!"Traversed {edges} dependency edges. Axioms {axs.toArray}."
  unless axs.toArray.size == 3 do throwError "Axiom list inconsistent with #print axioms"
