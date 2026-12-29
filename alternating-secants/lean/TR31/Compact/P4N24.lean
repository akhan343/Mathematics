module
public import TR31.Compact.Block193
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

private theorem test_r_4_24_131 : fastRoot Node.promoteCheck 4 24 131 92 21 9
    ⟨4,23,92,21,0,0,[([15,23,27,29,30,39,43,45,46,51,53,54,57,58,71,75,77,78,83,99,113,114,135,139,141,142,147,163,177,178,263,267,269,270,275,291,305,306,519,523,525,526,531,547,561,562,1031,1035,1037,1038,1043,1059,1073,1074,2055,2059,2061,2062,2067,2083,2097,2098,4103,4107,4109,4110,4115,4131,4145,4146,8199,8203,8205,8206,8211,8227,8241,8242,16391,16395,16397,16398,16403,16419,16433,16434,32775,32779,32781,32782,32787,32803,32817,32818,65543,65547,65549,65550,65555,65571,65585,65586,131079,131083,131085,131086,131091,131107,131121,131122,262151,262155,262157,262158,262163,262179,262193,262194,524295,524299,524301,524302,524307,524323,524337,524338,1048583,1048587,1048589,1048590,1048595,1048611,1048625,1048626,2097159,2097163,2097165,2097166,2097171,2097187,2097201,2097202,4194311,4194315,4194317,4194318,4194323,4194339,4194353,4194354],9)]⟩ ⟨20,23,21,92,0,0,[([8388557,8388558,8388565,8388569,8388572,8388581,8388585,8388588,8388593,8388594,8388596,8388600],9)]⟩
    (.cut ⟨4,21,0,5,0,[2]⟩
    (.cut ⟨14,4,0,2,0,[2]⟩
    (.cut ⟨4,10,0,5,0,[0]⟩
    (.cut ⟨10,14,0,7,0,[]⟩
    (.cut ⟨12,4,0,2,0,[]⟩
    (.cut ⟨10,5,0,2,0,[]⟩
    (.cut ⟨5,16,0,8,0,[]⟩
    (.cut ⟨7,6,0,3,0,[]⟩
    (.cut ⟨6,6,0,3,0,[]⟩
    (.num 4 14 TR31.Binary.Compact0219.groups TR31.Binary.Compact0219.valid) (.num 3 14 TR31.Binary.Compact0199.groups TR31.Binary.Compact0199.valid)) (.num 3 15 TR31.Binary.Compact0202.groups TR31.Binary.Compact0202.valid)) (.num 3 16 TR31.Binary.Compact0204.groups TR31.Binary.Compact0204.valid)) (.cut ⟨0,0,28,0,0,[16]⟩
    (.cut ⟨0,1,10,0,0,[15]⟩
    (.pro 24) .bc) .bc)) (.cut ⟨0,0,31,0,0,[17]⟩
    (.cut ⟨0,0,17,0,0,[16]⟩
    (.pro 26) .bc) .bc)) (.cut ⟨0,0,35,0,4,[18]⟩
    (.num 3 18 TR31.Binary.Compact0210.groups TR31.Binary.Compact0210.valid) .bc)) (.cut ⟨0,0,40,0,2,[19,19]⟩
    (.cut ⟨0,0,26,0,0,[18,18,18]⟩
    (.num 3 18 TR31.Binary.Compact0207.groups TR31.Binary.Compact0207.valid) .bc) .bc)) (.cut ⟨0,0,45,0,0,[20,20]⟩
    (.cut ⟨0,0,29,0,0,[19,19]⟩
    (.num 3 19 TR31.Binary.Compact0216.groups TR31.Binary.Compact0216.valid) .bc) .bc)) (.cut ⟨0,0,50,0,0,[21,21]⟩
    (.cut ⟨0,0,37,0,0,[3,20]⟩
    (.num 3 20 TR31.Binary.Compact0224.groups TR31.Binary.Compact0224.valid) .bc) .bc))
    (.dual (.cut ⟨0,0,54,0,0,[22]⟩
    (.cut ⟨0,0,27,0,0,[0]⟩
    (.cut ⟨0,0,11,0,0,[0]⟩
    (.pro 51) .bc) .bc) .bc)) := by decide +kernel

theorem r_4_24_131 (rules : Rules) (e : Extra Node.promoteCheck) (pr : Prior 4 24) : Goal 4 24 131 :=
  fastProve rules e (fun _ => pr) test_r_4_24_131

private theorem test_r_4_24_132 : fastRoot Node.promoteCheck 4 24 132 110 22 0
    ⟨4,23,109,22,0,0,[([131085,131086,262151,262155,262157,262158,524295,524299,524301,524302,1048583,1048587,1048589,1048590,2097159,2097163,2097165,2097166,4194311,4194315,4194317,4194318],1)]⟩ ⟨20,23,21,110,0,0,[([2096639,2096895,2097023,2097087,2097119,2097135,2097143,2097147,2097149,2097150,2621439,2883583,3014655,3080191,3112959,3129343,3137535,3141631,3143679,3144703,3145215,3145471,3145599,3145663,3145695,3145711,3145719,3145723,3145725,3145726,4718591,4980735,5111807,5177343,5210111,5226495,5234687,5238783,5240831,5241855,5242367,5242623,5242751,5242815,5242847,5242863,5242871,5242875,5242877,5242878],1)]⟩
    (.cut ⟨17,8,0,4,0,[0]⟩
    (.cut ⟨16,6,0,3,0,[0]⟩
    (.cut ⟨11,16,0,8,0,[]⟩
    (.cut ⟨10,14,0,7,0,[]⟩
    (.cut ⟨12,4,0,2,0,[]⟩
    (.cut ⟨12,0,0,0,0,[]⟩
    (.cut ⟨7,10,0,5,0,[]⟩
    (.cut ⟨8,4,0,2,0,[]⟩
    (.cut ⟨8,0,0,0,0,[]⟩
    (.num 4 14 TR31.Binary.Compact0221.groups TR31.Binary.Compact0221.valid) (.cut ⟨0,0,8,0,0,[]⟩
    (.pro 30) .bc)) (.cut ⟨0,0,16,0,0,[14]⟩
    (.pro 22) .bc)) (.cut ⟨0,0,24,0,0,[15]⟩
    (.pro 24) .bc)) (.cut ⟨0,0,26,0,0,[]⟩
    (.cut ⟨0,0,5,0,0,[]⟩
    (.pro 36) .bc) .bc)) (.cut ⟨0,0,31,0,0,[17]⟩
    (.cut ⟨0,0,12,0,0,[16]⟩
    (.pro 26) .bc) .bc)) (.cut ⟨0,0,35,0,4,[18]⟩
    (.num 3 18 TR31.Binary.Compact0206.groups TR31.Binary.Compact0206.valid) .bc)) (.cut ⟨0,0,40,0,2,[19]⟩
    (.cut ⟨0,0,21,0,0,[18,18]⟩
    (.num 3 18 TR31.Binary.Compact0208.groups TR31.Binary.Compact0208.valid) .bc) .bc)) (.cut ⟨0,0,44,0,3,[20,20]⟩
    (.cut ⟨0,0,26,0,0,[19,19,19]⟩
    (.num 3 19 TR31.Binary.Compact0212.groups TR31.Binary.Compact0212.valid) .bc) .bc)) (.cut ⟨0,0,48,0,4,[21,21]⟩
    (.cut ⟨0,0,33,0,1,[20,20,20]⟩
    (.num 3 20 TR31.Binary.Compact0223.groups TR31.Binary.Compact0223.valid) .bc) .bc))
    (.dual (.cut ⟨0,0,52,0,9,[0]⟩
    (.cut ⟨0,0,30,0,5,[0,21]⟩
    (.cut ⟨0,0,0,0,0,[20,20,20]⟩
    (.num 3 20 TR31.Binary.Compact0227.groups TR31.Binary.Compact0227.valid) .bc) .bc) .bc)) := by decide +kernel

theorem r_4_24_132 (rules : Rules) (e : Extra Node.promoteCheck) (pr : Prior 4 24) : Goal 4 24 132 :=
  fastProve rules e (fun _ => pr) test_r_4_24_132

end TR31.Forest.Compact
