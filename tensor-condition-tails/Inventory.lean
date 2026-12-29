import TR05

/-! Record every project constant, including recursors, for comparison with
Lean4Lean's report of the additions made to the environment. -/
open Lean

set_option maxHeartbeats 8000000 in
run_cmd do
  let env ← getEnv
  IO.println "module\tkind\tmode\tname"
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`TR05).isPrefixOf mod then
      for c in data.constants do
        let kind := match c with
          | .defnInfo _ => "defnDecl"
          | .thmInfo _ => "thmDecl"
          | .inductInfo _ => "inductDecl"
          | .recInfo _ => "recursor"
          | .ctorInfo _ => "constructor"
          | .opaqueInfo _ => "opaqueDecl"
          | .axiomInfo _ => "axiomDecl"
          | .quotInfo _ => "quotDecl"
        let safety := if c.isUnsafe then "unsafe" else if c.isPartial then "partial" else "safe"
        IO.println s!"{mod}\t{kind}\t{safety}\t{c.name}"
