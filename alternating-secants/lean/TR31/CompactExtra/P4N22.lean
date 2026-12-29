module
public import TR31.CompactExtra.Block076
public import TR31.CompactExtra.Block085
public import TR31.CompactExtra.Block090
public import TR31.Forest
public import TR31.ForestFast
public import TR31.NodePromoteCheck

/- Emitted by code/orbit/forest.py. -/
@[expose] public section
namespace TR31.Forest.CompactExtra
set_option maxRecDepth 85000
set_option maxHeartbeats 150000000
set_option Elab.async false

private theorem test_r_4_22_100 : fastRoot Node.promoteCheck 4 22 100 82 18 0
    ⟨4,21,82,18,0,0,[]⟩ ⟨18,21,18,82,0,0,[]⟩
    (.cut ⟨11,16,0,8,0,[]⟩
    (.cut ⟨12,8,0,4,0,[]⟩
    (.cut ⟨12,4,0,2,0,[]⟩
    (.cut ⟨7,14,0,7,0,[]⟩
    (.cut ⟨9,4,0,2,0,[]⟩
    (.cut ⟨3,18,0,9,0,[]⟩
    (.cut ⟨8,0,0,0,0,[]⟩
    (.num 4 14 TR31.Binary.CompactExtra0093.groups TR31.Binary.CompactExtra0093.valid) (.num 3 14 TR31.Binary.CompactExtra0078.groups TR31.Binary.CompactExtra0078.valid)) (.num 3 15 TR31.Binary.CompactExtra0081.groups TR31.Binary.CompactExtra0081.valid)) (.num 3 16 TR31.Binary.CompactExtra0082.groups TR31.Binary.CompactExtra0082.valid)) (.num 3 17 TR31.Binary.CompactExtra0084.groups TR31.Binary.CompactExtra0084.valid)) (.cut ⟨0,0,31,0,0,[17]⟩
    (.cut ⟨0,0,16,0,0,[16]⟩
    (.pro 26) .bc) .bc)) (.cut ⟨0,0,35,0,4,[18]⟩
    (.num 3 18 TR31.Binary.CompactExtra0088.groups TR31.Binary.CompactExtra0088.valid) .bc)) (.cut ⟨0,0,40,0,2,[19]⟩
    (.cut ⟨0,0,27,0,0,[18,18]⟩
    (.num 3 18 TR31.Binary.CompactExtra0086.groups TR31.Binary.CompactExtra0086.valid) .bc) .bc))
    (.dual (.cut ⟨0,0,44,0,0,[]⟩
    (.cut ⟨0,0,37,0,0,[]⟩
    (.pro 3) .bc) .bc)) := by decide +kernel

theorem r_4_22_100 (rules : Rules) (e : Extra Node.promoteCheck) (pr : Prior 4 22) : Goal 4 22 100 :=
  fastProve rules e (fun _ => pr) test_r_4_22_100

private theorem test_r_4_22_101 : fastRoot Node.promoteCheck 4 22 101 82 19 0
    ⟨4,21,81,19,0,0,[([141,142,263,267,269,270,519,523,525,526,1031,1035,1037,1038,2055,2059,2061,2062,4103,4107,4109,4110,8199,8203,8205,8206,16391,16395,16397,16398,32775,32779,32781,32782,65543,65547,65549,65550,131079,131083,131085,131086,262151,262155,262157,262158,524295,524299,524301,524302,1048583,1048587,1048589,1048590],1)]⟩ ⟨18,21,18,82,0,0,[([1308671,1309695,1310207,1310463,1310591,1310655,1310687,1310703,1310711,1310715,1310717,1310718],1)]⟩
    (.cut ⟨13,8,0,3,0,[0]⟩
    (.cut ⟨7,22,0,11,0,[0]⟩
    (.cut ⟨12,4,0,2,0,[]⟩
    (.cut ⟨11,2,0,1,0,[]⟩
    (.cut ⟨5,16,0,8,0,[]⟩
    (.cut ⟨7,6,0,3,0,[]⟩
    (.cut ⟨6,6,0,3,0,[]⟩
    (.num 4 14 TR31.Binary.CompactExtra0093.groups TR31.Binary.CompactExtra0093.valid) (.num 3 14 TR31.Binary.CompactExtra0079.groups TR31.Binary.CompactExtra0079.valid)) (.num 3 15 TR31.Binary.CompactExtra0080.groups TR31.Binary.CompactExtra0080.valid)) (.num 3 16 TR31.Binary.CompactExtra0083.groups TR31.Binary.CompactExtra0083.valid)) (.cut ⟨0,0,27,0,0,[16]⟩
    (.cut ⟨0,0,11,0,0,[15]⟩
    (.pro 24) .bc) .bc)) (.cut ⟨0,0,31,0,0,[17]⟩
    (.cut ⟨0,0,18,0,0,[16]⟩
    (.pro 26) .bc) .bc)) (.cut ⟨0,0,36,0,1,[18,18]⟩
    (.num 3 18 TR31.Binary.CompactExtra0090.groups TR31.Binary.CompactExtra0090.valid) .bc)) (.cut ⟨0,0,40,0,1,[19,19]⟩
    (.cut ⟨0,0,26,0,0,[18,18,18]⟩
    (.num 3 18 TR31.Binary.CompactExtra0087.groups TR31.Binary.CompactExtra0087.valid) .bc) .bc))
    (.dual (.cut ⟨0,0,44,0,3,[0]⟩
    (.cut ⟨0,0,31,0,0,[19,19]⟩
    (.num 3 19 TR31.Binary.CompactExtra0092.groups TR31.Binary.CompactExtra0092.valid) .bc) .bc)) := by decide +kernel

theorem r_4_22_101 (rules : Rules) (e : Extra Node.promoteCheck) (pr : Prior 4 22) : Goal 4 22 101 :=
  fastProve rules e (fun _ => pr) test_r_4_22_101

end TR31.Forest.CompactExtra
