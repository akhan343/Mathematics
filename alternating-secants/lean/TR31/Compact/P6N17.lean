module
public import TR31.Compact.Block000
public import TR31.Compact.Block031
public import TR31.Compact.Block051
public import TR31.Compact.Block069
public import TR31.Compact.Block086
public import TR31.Compact.Block103
public import TR31.Compact.Block136
public import TR31.Compact.Block151
public import TR31.Compact.Block166
public import TR31.Compact.Block180
public import TR31.Forest
public import TR31.ForestFast
public import TR31.NodePromoteCheck

/- Emitted by code/orbit/forest.py. -/
@[expose] public section
namespace TR31.Forest.Compact
set_option maxRecDepth 85000
set_option maxHeartbeats 150000000
set_option Elab.async false

private theorem test_r_6_17_184 : fastRoot Node.promoteCheck 6 17 184 119 65 0
    ⟨6,16,119,65,0,0,[]⟩ ⟨11,16,65,119,0,0,[]⟩
    (.cut ⟨49,0,0,0,0,[]⟩
    (.cut ⟨34,11,0,0,0,[]⟩
    (.cut ⟨24,11,0,0,0,[]⟩
    (.cut ⟨12,30,0,0,0,[]⟩
    (.cut ⟨0,59,0,24,0,[]⟩
    (.dual (.cut ⟨0,0,38,0,0,[]⟩
    .bc .bc)) .bc) (.cut ⟨0,30,0,0,0,[]⟩
    (.pro 30) .bc)) (.cut ⟨8,0,1,0,3,[]⟩
    (.cut ⟨9,0,0,0,0,[5]⟩
    (.cut ⟨7,1,0,0,0,[]⟩
    (.num 5 10 TR31.Binary.Compact0177.groups TR31.Binary.Compact0177.valid) (.pro 6)) (.cut ⟨2,0,9,0,0,[]⟩
    (.num 4 10 TR31.Binary.Compact0048.groups TR31.Binary.Compact0048.valid) (.num 3 10 TR31.Binary.Compact0013.groups TR31.Binary.Compact0013.valid))) (.pro 32))) (.cut ⟨16,0,0,0,0,[]⟩
    (.cut ⟨9,0,4,0,16,[]⟩
    (.cut ⟨7,0,0,0,0,[5]⟩
    (.cut ⟨0,14,14,0,0,[]⟩
    (.num 5 10 TR31.Binary.Compact0145.groups TR31.Binary.Compact0145.valid) .bc) (.num 4 11 TR31.Binary.Compact0189.groups TR31.Binary.Compact0189.valid)) (.pro 32)) (.cut ⟨3,0,13,0,0,[]⟩
    (.cut ⟨4,0,3,0,0,[]⟩
    (.cut ⟨4,0,1,0,0,[]⟩
    (.num 4 10 TR31.Binary.Compact0077.groups TR31.Binary.Compact0077.valid) (.num 3 10 TR31.Binary.Compact0017.groups TR31.Binary.Compact0017.valid)) (.num 3 11 TR31.Binary.Compact0027.groups TR31.Binary.Compact0027.valid)) (.cut ⟨0,0,14,0,0,[]⟩
    (.cut ⟨0,0,10,0,0,[]⟩
    (.pro 3) .bc) .bc)))) (.cut ⟨21,0,0,0,0,[]⟩
    (.cut ⟨0,18,70,0,0,[]⟩
    (.pro 8) .bc) (.cut ⟨4,0,23,0,2,[]⟩
    (.cut ⟨5,0,0,0,0,[7]⟩
    (.cut ⟨5,0,0,0,0,[]⟩
    (.cut ⟨3,3,1,1,0,[]⟩
    (.num 4 10 TR31.Binary.Compact0083.groups TR31.Binary.Compact0083.valid) (.num 3 10 TR31.Binary.Compact0014.groups TR31.Binary.Compact0014.valid)) (.cut ⟨0,0,7,0,0,[]⟩
    (.pro 21) .bc)) (.cut ⟨0,0,12,0,0,[]⟩
    (.cut ⟨0,0,2,0,0,[]⟩
    (.pro 21) .bc) .bc)) (.num 3 13 TR31.Binary.Compact0185.groups TR31.Binary.Compact0185.valid))))
    (.dual (.cut ⟨26,0,0,0,0,[]⟩
    (.cut ⟨21,0,0,0,10,[]⟩
    (.cut ⟨0,9,89,0,2,[7]⟩
    (.cut ⟨9,0,2,0,6,[6]⟩
    (.cut ⟨8,0,3,0,0,[5]⟩
    (.cut ⟨0,19,7,0,0,[]⟩
    (.num 5 10 TR31.Binary.Compact0153.groups TR31.Binary.Compact0153.valid) .bc) (.num 4 11 TR31.Binary.Compact0184.groups TR31.Binary.Compact0184.valid)) (.pro 32)) .bc) (.cut ⟨3,0,18,0,0,[]⟩
    (.cut ⟨6,0,0,0,0,[]⟩
    (.cut ⟨5,0,0,0,0,[]⟩
    (.cut ⟨4,0,0,0,0,[]⟩
    (.num 4 10 TR31.Binary.Compact0060.groups TR31.Binary.Compact0060.valid) (.num 3 10 TR31.Binary.Compact0008.groups TR31.Binary.Compact0008.valid)) (.cut ⟨0,0,7,0,0,[]⟩
    (.pro 21) .bc)) (.num 3 12 TR31.Binary.Compact0112.groups TR31.Binary.Compact0112.valid)) (.cut ⟨0,0,17,0,0,[]⟩
    (.cut ⟨0,0,14,0,0,[]⟩
    (.cut ⟨0,0,5,0,0,[]⟩
    (.pro 21) .bc) .bc) .bc))) (.cut ⟨4,0,35,0,0,[]⟩
    (.cut ⟨6,0,0,0,0,[]⟩
    (.cut ⟨6,0,0,0,0,[]⟩
    (.cut ⟨5,0,1,0,0,[]⟩
    (.cut ⟨4,0,1,0,1,[]⟩
    (.num 4 10 TR31.Binary.Compact0095.groups TR31.Binary.Compact0095.valid) (.num 3 10 TR31.Binary.Compact0004.groups TR31.Binary.Compact0004.valid)) (.cut ⟨0,0,6,0,0,[]⟩
    (.pro 21) .bc)) (.cut ⟨0,0,10,0,0,[]⟩
    (.pro 24) .bc)) (.cut ⟨0,0,14,0,0,[]⟩
    (.cut ⟨0,0,2,0,0,[]⟩
    (.pro 24) .bc) .bc)) (.cut ⟨0,0,20,0,6,[]⟩
    (.cut ⟨0,0,5,0,0,[12]⟩
    (.cut ⟨0,0,12,0,0,[8]⟩
    (.cut ⟨0,0,8,0,0,[]⟩
    (.pro 21) .bc) .bc) .bc) .bc)))) := by decide +kernel

theorem r_6_17_184 (rules : Rules) (e : Extra Node.promoteCheck) (pr : Prior 6 17) : Goal 6 17 184 :=
  fastProve rules e (fun _ => pr) test_r_6_17_184

private theorem test_r_6_17_185 : fastRoot Node.promoteCheck 6 17 185 116 65 2
    ⟨6,16,116,65,0,0,[([63,95,111,119,123,125,126,159,175,183,187,189,190,207,215,219,221,222,231,235,237,238,287,303,311,315,317,318,335,399,455,459,461,462,543,559,567,571,573,574,591,655,711,715,717,718,1055,1071,1079,1083,1085,1086,1103,1167,1223,1227,1229,1230,2079,2095,2103,2107,2109,2110,2127,2191,2247,2251,2253,2254,4127,4143,4151,4155,4157,4158,4175,4239,4295,4299,4301,4302,8223,8239,8247,8251,8253,8254,8271,8335,8391,8395,8397,8398,16415,16431,16439,16443,16445,16446,16463,16527,16583,16587,16589,16590,32799,32815,32823,32827,32829,32830,32847,32911,32967,32971,32973,32974],1),([235,237,238,287,303,311,315,317,318,335,399,455,459,461,462,543,559,567,571,573,574,591,655,711,715,717,718,1055,1071,1079,1083,1085,1086,1103,1167,1223,1227,1229,1230,2079,2095,2103,2107,2109,2110,2127,2191,2247,2251,2253,2254,4127,4143,4151,4155,4157,4158,4175,4239,4295,4299,4301,4302,8223,8239,8247,8251,8253,8254,8271,8335,8391,8395,8397,8398,16415,16431,16439,16443,16445,16446,16463,16527,16583,16587,16589,16590,32799,32815,32823,32827,32829,32830,32847,32911,32967,32971,32973,32974],1)]⟩ ⟨11,16,65,116,0,0,[([65329,65330,65332,65336,65361,65377,65392,65425,65441,65456,65473,65474,65476,65480,65488,65504],2)]⟩
    (.cut ⟨46,8,0,3,0,[4,4]⟩
    (.cut ⟨34,11,0,5,0,[4,4]⟩
    (.cut ⟨24,2,0,0,0,[0,0]⟩
    (.cut ⟨12,30,0,0,0,[]⟩
    (.cut ⟨0,59,0,24,0,[]⟩
    (.dual (.cut ⟨0,0,38,0,0,[]⟩
    .bc .bc)) .bc) (.cut ⟨0,30,0,0,0,[]⟩
    (.pro 30) .bc)) (.cut ⟨6,0,1,0,3,[0,0]⟩
    (.cut ⟨8,1,3,0,0,[5]⟩
    (.cut ⟨7,0,0,0,0,[]⟩
    (.num 5 10 TR31.Binary.Compact0175.groups TR31.Binary.Compact0175.valid) (.num 4 10 TR31.Binary.Compact0042.groups TR31.Binary.Compact0042.valid)) (.cut ⟨1,0,15,0,0,[]⟩
    (.num 4 10 TR31.Binary.Compact0048.groups TR31.Binary.Compact0048.valid) (.cut ⟨0,0,9,0,0,[]⟩
    (.cut ⟨0,0,7,0,0,[]⟩
    (.cut ⟨0,0,4,0,0,[]⟩
    (.cut ⟨0,0,2,0,0,[]⟩
    .bc .bc) .bc) .bc) .bc))) (.pro 31))) (.cut ⟨15,0,0,0,0,[4,4,3]⟩
    (.cut ⟨0,22,32,0,2,[5]⟩
    (.pro 6) .bc) (.cut ⟨1,5,20,0,0,[0]⟩
    (.pro 8) (.num 3 12 TR31.Binary.Compact0113.groups TR31.Binary.Compact0113.valid)))) (.cut ⟨18,0,0,0,0,[4,0,3]⟩
    (.cut ⟨0,18,70,0,0,[4,6]⟩
    (.cut ⟨12,0,0,0,0,[6]⟩
    (.cut ⟨9,0,0,0,0,[6]⟩
    (.cut ⟨7,0,0,0,0,[6]⟩
    .bc (.pro 24)) (.num 4 11 TR31.Binary.Compact0190.groups TR31.Binary.Compact0190.valid)) (.cut ⟨2,0,14,0,0,[]⟩
    (.cut ⟨4,0,0,0,0,[]⟩
    (.num 4 10 TR31.Binary.Compact0061.groups TR31.Binary.Compact0061.valid) (.num 3 10 TR31.Binary.Compact0017.groups TR31.Binary.Compact0017.valid)) (.num 3 11 TR31.Binary.Compact0026.groups TR31.Binary.Compact0026.valid))) .bc) (.cut ⟨1,0,28,0,0,[0,0]⟩
    (.cut ⟨5,0,0,0,0,[5]⟩
    (.cut ⟨5,0,0,0,0,[5]⟩
    (.cut ⟨3,3,0,0,0,[5]⟩
    (.num 4 10 TR31.Binary.Compact0103.groups TR31.Binary.Compact0103.valid) (.num 3 10 TR31.Binary.Compact0011.groups TR31.Binary.Compact0011.valid)) (.cut ⟨0,0,7,0,0,[]⟩
    (.pro 21) .bc)) (.cut ⟨0,0,12,0,0,[]⟩
    (.pro 24) .bc)) (.num 3 13 TR31.Binary.Compact0181.groups TR31.Binary.Compact0181.valid))))
    (.dual (.cut ⟨25,0,0,0,26,[4]⟩
    (.cut ⟨17,0,0,0,28,[4,8]⟩
    (.cut ⟨13,0,0,0,2,[7]⟩
    (.cut ⟨0,10,60,0,0,[6]⟩
    (.cut ⟨9,0,0,0,0,[]⟩
    (.cut ⟨0,17,2,0,0,[]⟩
    (.num 5 10 TR31.Binary.Compact0163.groups TR31.Binary.Compact0163.valid) .bc) (.pro 4)) .bc) (.cut ⟨0,0,38,0,0,[]⟩
    (.pro 32) .bc)) (.cut ⟨0,0,49,0,0,[0]⟩
    (.pro 36) .bc)) (.cut ⟨3,0,35,0,0,[0]⟩
    (.cut ⟨6,0,0,0,0,[3]⟩
    (.cut ⟨6,0,0,0,0,[3]⟩
    (.cut ⟨5,0,0,0,0,[]⟩
    (.cut ⟨4,0,2,0,0,[]⟩
    (.num 4 10 TR31.Binary.Compact0084.groups TR31.Binary.Compact0084.valid) (.num 3 10 TR31.Binary.Compact0008.groups TR31.Binary.Compact0008.valid)) (.cut ⟨0,0,5,0,0,[]⟩
    (.pro 21) .bc)) (.cut ⟨0,0,10,0,0,[]⟩
    (.pro 24) .bc)) (.cut ⟨0,0,14,0,0,[]⟩
    (.cut ⟨0,0,2,0,0,[]⟩
    (.pro 24) .bc) .bc)) (.cut ⟨0,0,21,0,0,[]⟩
    (.cut ⟨0,0,17,0,0,[]⟩
    (.cut ⟨0,0,14,0,0,[]⟩
    (.cut ⟨0,0,7,0,0,[]⟩
    (.pro 21) .bc) .bc) .bc) .bc)))) := by decide +kernel

theorem r_6_17_185 (rules : Rules) (e : Extra Node.promoteCheck) (pr : Prior 6 17) : Goal 6 17 185 :=
  fastProve rules e (fun _ => pr) test_r_6_17_185

end TR31.Forest.Compact
