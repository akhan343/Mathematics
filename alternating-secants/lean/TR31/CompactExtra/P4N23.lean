module
public import TR31.CompactExtra.Block076
public import TR31.CompactExtra.Block085
public import TR31.CompactExtra.Block090
public import TR31.CompactExtra.Block094
public import TR31.Forest
public import TR31.ForestFast
public import TR31.NodePromoteCheck

/- Emitted by code/orbit/forest.py. -/
@[expose] public section
namespace TR31.Forest.CompactExtra
set_option maxRecDepth 85000
set_option maxHeartbeats 150000000
set_option Elab.async false

private theorem test_r_4_23_115 : fastRoot Node.promoteCheck 4 23 115 95 20 0
    ⟨4,22,95,20,0,0,[]⟩ ⟨19,22,20,95,0,0,[]⟩
    (.cut ⟨12,18,0,6,0,[]⟩
    (.cut ⟨13,10,0,5,0,[]⟩
    (.cut ⟨10,14,0,7,0,[]⟩
    (.cut ⟨12,4,0,2,0,[]⟩
    (.cut ⟨10,5,0,2,0,[]⟩
    (.cut ⟨5,16,0,8,0,[]⟩
    (.cut ⟨7,6,0,3,0,[]⟩
    (.cut ⟨6,6,0,3,0,[]⟩
    (.num 4 14 TR31.Binary.CompactExtra0093.groups TR31.Binary.CompactExtra0093.valid) (.num 3 14 TR31.Binary.CompactExtra0079.groups TR31.Binary.CompactExtra0079.valid)) (.num 3 15 TR31.Binary.CompactExtra0080.groups TR31.Binary.CompactExtra0080.valid)) (.num 3 16 TR31.Binary.CompactExtra0083.groups TR31.Binary.CompactExtra0083.valid)) (.cut ⟨0,0,28,0,0,[16]⟩
    (.cut ⟨0,1,10,0,0,[15]⟩
    (.pro 24) .bc) .bc)) (.cut ⟨0,0,31,0,0,[17]⟩
    (.cut ⟨0,0,17,0,0,[16]⟩
    (.pro 26) .bc) .bc)) (.cut ⟨0,0,35,0,4,[18]⟩
    (.num 3 18 TR31.Binary.CompactExtra0089.groups TR31.Binary.CompactExtra0089.valid) .bc)) (.cut ⟨0,0,40,0,2,[19]⟩
    (.cut ⟨0,0,26,0,0,[18,18]⟩
    (.num 3 18 TR31.Binary.CompactExtra0085.groups TR31.Binary.CompactExtra0085.valid) .bc) .bc)) (.cut ⟨0,0,45,0,1,[20]⟩
    (.cut ⟨0,0,36,0,0,[19,19]⟩
    (.num 3 19 TR31.Binary.CompactExtra0091.groups TR31.Binary.CompactExtra0091.valid) .bc) .bc))
    (.dual (.cut ⟨0,0,47,0,9,[]⟩
    (.cut ⟨0,0,30,0,0,[16]⟩
    (.num 3 20 TR31.Binary.CompactExtra0094.groups TR31.Binary.CompactExtra0094.valid) .bc) .bc)) := by decide +kernel

theorem r_4_23_115 (rules : Rules) (e : Extra Node.promoteCheck) (pr : Prior 4 23) : Goal 4 23 115 :=
  fastProve rules e (fun _ => pr) test_r_4_23_115

end TR31.Forest.CompactExtra
