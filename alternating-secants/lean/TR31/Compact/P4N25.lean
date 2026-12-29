module
public import TR31.Compact.Block203
public import TR31.Compact.Block209
public import TR31.Compact.Block214
public import TR31.Compact.Block218
public import TR31.Compact.Block222
public import TR31.Compact.Block226
public import TR31.Forest
public import TR31.ForestFast
public import TR31.NodePromoteCheck

/- Emitted by code/orbit/forest.py. -/
@[expose] public section
namespace TR31.Forest.Compact
set_option maxRecDepth 85000
set_option maxHeartbeats 150000000
set_option Elab.async false

private theorem test_r_4_25_148 : fastRoot Node.promoteCheck 4 25 148 125 23 0
    ⟨4,24,125,23,0,0,[]⟩ ⟨21,24,23,125,0,0,[]⟩
    (.cut ⟨21,2,0,1,0,[]⟩
    (.cut ⟨20,0,0,0,0,[]⟩
    (.cut ⟨12,18,0,9,0,[]⟩
    (.cut ⟨14,7,0,3,0,[]⟩
    (.cut ⟨8,20,0,10,0,[]⟩
    (.cut ⟨12,4,0,2,0,[]⟩
    (.cut ⟨12,0,0,0,0,[]⟩
    (.cut ⟨10,2,0,1,0,[]⟩
    (.cut ⟨8,4,0,2,0,[]⟩
    (.cut ⟨8,0,0,0,0,[]⟩
    (.num 4 14 TR31.Binary.Compact0222.groups TR31.Binary.Compact0222.valid) (.pro 33)) (.cut ⟨0,0,8,0,0,[14]⟩
    (.pro 22) .bc)) (.cut ⟨0,0,16,0,0,[15]⟩
    (.pro 24) .bc)) (.cut ⟨0,0,26,0,0,[]⟩
    (.pro 39) .bc)) (.cut ⟨0,0,31,0,0,[17]⟩
    (.cut ⟨0,0,7,0,0,[16]⟩
    (.pro 26) .bc) .bc)) (.cut ⟨0,0,35,0,4,[18]⟩
    (.num 3 18 TR31.Binary.Compact0205.groups TR31.Binary.Compact0205.valid) .bc)) (.cut ⟨0,0,40,0,0,[19]⟩
    (.cut ⟨0,1,18,0,0,[18]⟩
    (.pro 30) .bc) .bc)) (.cut ⟨0,0,44,0,4,[20]⟩
    (.cut ⟨0,0,20,0,0,[19,19]⟩
    (.num 3 19 TR31.Binary.Compact0213.groups TR31.Binary.Compact0213.valid) .bc) .bc)) (.cut ⟨0,0,48,0,0,[]⟩
    (.cut ⟨0,0,36,0,0,[]⟩
    (.pro 51) .bc) .bc)) (.cut ⟨0,0,54,0,0,[22]⟩
    (.cut ⟨0,0,47,0,0,[21]⟩
    (.cut ⟨0,0,3,0,0,[0]⟩
    (.pro 51) .bc) .bc) .bc))
    (.dual (.cut ⟨0,0,60,0,0,[]⟩
    (.cut ⟨0,0,52,0,0,[]⟩
    (.cut ⟨0,0,13,0,0,[]⟩
    (.pro 54) .bc) .bc) .bc)) := by decide +kernel

theorem r_4_25_148 (rules : Rules) (e : Extra Node.promoteCheck) (pr : Prior 4 25) : Goal 4 25 148 :=
  fastProve rules e (fun _ => pr) test_r_4_25_148

private theorem test_r_4_25_149 : fastRoot Node.promoteCheck 4 25 149 125 24 0
    ⟨4,24,124,24,0,0,[([29,30,39,43,45,46,71,75,77,78,135,139,141,142,263,267,269,270,519,523,525,526,1031,1035,1037,1038,2055,2059,2061,2062,4103,4107,4109,4110,8199,8203,8205,8206,16391,16395,16397,16398,32775,32779,32781,32782,65543,65547,65549,65550,131079,131083,131085,131086,262151,262155,262157,262158,524295,524299,524301,524302,1048583,1048587,1048589,1048590,2097159,2097163,2097165,2097166,4194311,4194315,4194317,4194318,8388615,8388619,8388621,8388622],1)]⟩ ⟨21,24,23,125,0,0,[([4193791,4194047,4194175,4194239,4194271,4194287,4194295,4194299,4194301,4194302,5242879,5767167,6029311,6160383,6225919,6258687,6275071,6283263,6287359,6289407,6290431,6290943,6291199,6291327,6291391,6291423,6291439,6291447,6291451,6291453,6291454,9437183,9961471,10223615,10354687,10420223,10452991,10469375,10477567,10481663,10483711,10484735,10485247,10485503,10485631,10485695,10485727,10485743,10485751,10485755,10485757,10485758],1)]⟩
    (.cut ⟨13,23,0,8,0,[0]⟩
    (.cut ⟨20,0,0,0,0,[]⟩
    (.cut ⟨14,12,0,6,0,[]⟩
    (.cut ⟨13,10,0,5,0,[]⟩
    (.cut ⟨8,20,0,10,0,[]⟩
    (.cut ⟨12,4,0,2,0,[]⟩
    (.cut ⟨12,0,0,0,0,[]⟩
    (.cut ⟨9,4,0,2,0,[]⟩
    (.cut ⟨8,4,0,2,0,[]⟩
    (.cut ⟨6,6,0,3,0,[]⟩
    (.num 4 14 TR31.Binary.Compact0220.groups TR31.Binary.Compact0220.valid) (.cut ⟨0,0,9,0,0,[13]⟩
    (.pro 20) .bc)) (.cut ⟨0,0,15,0,0,[14]⟩
    (.pro 22) .bc)) (.cut ⟨0,0,23,0,0,[15]⟩
    (.pro 24) .bc)) (.cut ⟨0,0,26,0,0,[]⟩
    (.cut ⟨0,0,6,0,0,[]⟩
    (.pro 36) .bc) .bc)) (.cut ⟨0,0,31,0,0,[17]⟩
    (.cut ⟨0,0,13,0,0,[16]⟩
    (.pro 26) .bc) .bc)) (.cut ⟨0,0,35,0,4,[18]⟩
    (.num 3 18 TR31.Binary.Compact0209.groups TR31.Binary.Compact0209.valid) .bc)) (.cut ⟨0,0,40,0,2,[19]⟩
    (.num 3 19 TR31.Binary.Compact0215.groups TR31.Binary.Compact0215.valid) .bc)) (.cut ⟨0,0,44,0,4,[20]⟩
    (.cut ⟨0,0,25,0,0,[19,19]⟩
    (.num 3 19 TR31.Binary.Compact0211.groups TR31.Binary.Compact0211.valid) .bc) .bc)) (.cut ⟨0,0,48,0,0,[]⟩
    (.cut ⟨0,0,42,0,0,[]⟩
    (.pro 3) .bc) .bc)) (.cut ⟨0,0,55,0,1,[22,22]⟩
    (.cut ⟨0,0,46,0,2,[21,21,21]⟩
    (.cut ⟨0,1,4,0,0,[20,20,20,20]⟩
    (.num 3 20 TR31.Binary.Compact0226.groups TR31.Binary.Compact0226.valid) .bc) .bc) .bc))
    (.dual (.cut ⟨0,0,59,0,4,[0]⟩
    (.cut ⟨0,0,43,0,0,[0,22]⟩
    (.cut ⟨0,0,15,0,0,[0,21]⟩
    (.pro 42) .bc) .bc) .bc)) := by decide +kernel

theorem r_4_25_149 (rules : Rules) (e : Extra Node.promoteCheck) (pr : Prior 4 25) : Goal 4 25 149 :=
  fastProve rules e (fun _ => pr) test_r_4_25_149

end TR31.Forest.Compact
