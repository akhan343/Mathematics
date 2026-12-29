module
public import TR31.Compact.Block000
public import TR31.Compact.Block069
public import TR31.Compact.Block086
public import TR31.Compact.Block166
public import TR31.Compact.Block180
public import TR31.Compact.Block193
public import TR31.Forest
public import TR31.ForestFast
public import TR31.NodePromoteCheck

/- Emitted by code/orbit/forest.py. -/
@[expose] public section
namespace TR31.Forest.Compact
set_option maxRecDepth 85000
set_option maxHeartbeats 150000000
set_option Elab.async false

private theorem test_r_5_20_204 : fastRoot Node.promoteCheck 5 20 204 153 51 0
    ⟨5,19,153,51,0,0,[]⟩ ⟨15,19,51,153,0,0,[]⟩
    (.cut ⟨40,12,0,4,0,[]⟩
    (.cut ⟨34,8,0,0,0,[]⟩
    (.cut ⟨30,0,0,0,0,[]⟩
    (.cut ⟨21,13,0,0,0,[]⟩
    (.cut ⟨16,14,0,0,0,[]⟩
    (.cut ⟨12,14,0,0,0,[]⟩
    (.cut ⟨0,44,0,0,0,[]⟩
    (.cut ⟨0,33,0,0,0,[]⟩
    (.cut ⟨0,24,0,0,0,[]⟩
    (.num 5 10 TR31.Binary.Compact0176.groups TR31.Binary.Compact0176.valid) .bc) .bc) .bc) (.cut ⟨0,13,0,0,0,[]⟩
    (.pro 8) .bc)) (.cut ⟨0,12,12,0,0,[]⟩
    (.pro 9) .bc)) (.cut ⟨0,10,28,0,0,[]⟩
    (.pro 10) .bc)) (.cut ⟨3,0,32,0,3,[]⟩
    (.cut ⟨6,0,8,0,0,[9]⟩
    (.cut ⟨6,0,5,0,0,[]⟩
    (.cut ⟨6,0,0,0,0,[]⟩
    (.cut ⟨5,0,0,0,0,[]⟩
    (.cut ⟨3,3,1,1,0,[]⟩
    (.num 4 10 TR31.Binary.Compact0079.groups TR31.Binary.Compact0079.valid) (.num 3 10 TR31.Binary.Compact0006.groups TR31.Binary.Compact0006.valid)) (.cut ⟨0,0,4,0,0,[]⟩
    (.pro 21) .bc)) (.cut ⟨0,0,9,0,0,[]⟩
    (.pro 24) .bc)) (.cut ⟨0,0,14,0,0,[]⟩
    (.cut ⟨0,0,6,0,0,[]⟩
    (.pro 24) .bc) .bc)) (.cut ⟨0,0,18,0,0,[]⟩
    (.cut ⟨0,0,14,0,0,[]⟩
    (.pro 27) .bc) .bc)) (.pro 36))) (.cut ⟨0,3,79,0,0,[]⟩
    (.cut ⟨7,0,0,0,0,[]⟩
    (.cut ⟨8,0,0,0,0,[]⟩
    (.cut ⟨0,20,0,10,0,[]⟩
    (.pro 36) (.num 3 13 TR31.Binary.Compact0187.groups TR31.Binary.Compact0187.valid)) (.num 3 14 TR31.Binary.Compact0196.groups TR31.Binary.Compact0196.valid)) (.cut ⟨0,0,22,0,0,[]⟩
    (.pro 33) .bc)) .bc)) (.cut ⟨0,0,104,0,1,[2]⟩
    (.cut ⟨8,0,0,0,0,[11]⟩
    (.cut ⟨9,0,3,0,0,[]⟩
    (.cut ⟨8,0,1,0,0,[]⟩
    (.cut ⟨7,0,1,0,0,[]⟩
    (.cut ⟨6,0,0,0,0,[]⟩
    (.cut ⟨2,8,2,3,0,[]⟩
    (.cut ⟨0,11,0,0,0,[]⟩
    (.num 4 10 TR31.Binary.Compact0086.groups TR31.Binary.Compact0086.valid) (.num 3 10 TR31.Binary.Compact0000.groups TR31.Binary.Compact0000.valid)) (.num 3 11 TR31.Binary.Compact0023.groups TR31.Binary.Compact0023.valid)) (.cut ⟨0,0,2,0,0,[]⟩
    (.pro 24) .bc)) (.cut ⟨0,0,9,0,0,[]⟩
    (.pro 27) .bc)) (.cut ⟨0,0,16,0,0,[]⟩
    (.pro 30) .bc)) (.cut ⟨0,0,20,0,0,[]⟩
    (.cut ⟨0,0,6,0,0,[]⟩
    (.pro 30) .bc) .bc)) (.cut ⟨0,0,25,0,0,[]⟩
    (.pro 36) .bc)) .bc))
    (.dual (.cut ⟨0,0,153,0,0,[]⟩
    (.pro 56) (.cut ⟨0,0,44,0,4,[]⟩
    .bc .bc))) := by decide +kernel

theorem r_5_20_204 (rules : Rules) (e : Extra Node.promoteCheck) (pr : Prior 5 20) : Goal 5 20 204 :=
  fastProve rules e (fun _ => pr) test_r_5_20_204

end TR31.Forest.Compact
