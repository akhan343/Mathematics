module
public import TR31.Compact.Block000
public import TR31.Compact.Block031
public import TR31.Compact.Block051
public import TR31.Compact.Block069
public import TR31.Compact.Block086
public import TR31.Compact.Block103
public import TR31.Compact.Block120
public import TR31.Compact.Block136
public import TR31.Compact.Block151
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

private theorem test_r_6_18_254 : fastRoot Node.promoteCheck 6 18 254 158 84 6
    ⟨6,17,158,84,0,0,[([63,95,111,119,123,125,126,159,175,183,187,189,190,207,215,219,221,222,231,235,237,238,287,303,311,315,317,318,335,399,455,459,461,462,543,559,567,571,573,574,591,655,711,715,717,718,1055,1071,1079,1083,1085,1086,1103,1167,1223,1227,1229,1230,2079,2095,2103,2107,2109,2110,2127,2191,2247,2251,2253,2254,4127,4143,4151,4155,4157,4158,4175,4239,4295,4299,4301,4302,8223,8239,8247,8251,8253,8254,8271,8335,8391,8395,8397,8398,16415,16431,16439,16443,16445,16446,16463,16527,16583,16587,16589,16590,32799,32815,32823,32827,32829,32830,32847,32911,32967,32971,32973,32974,65567,65583,65591,65595,65597,65598,65615,65679,65735,65739,65741,65742],6)]⟩ ⟨12,17,84,158,0,0,[([130865,130866,130868,130872,130897,130913,130928,130961,130977,130992,131009,131010,131012,131016,131024,131040],6)]⟩
    (.cut ⟨58,7,0,1,0,[4]⟩
    (.cut ⟨46,11,0,2,0,[4]⟩
    (.cut ⟨27,17,0,1,0,[0]⟩
    (.cut ⟨0,117,0,0,0,[]⟩
    (.cut ⟨17,7,0,0,0,[]⟩
    (.cut ⟨10,12,0,0,0,[]⟩
    (.dual (.cut ⟨0,0,42,0,0,[]⟩
    .bc (.num 4 10 TR31.Binary.Compact0106.groups TR31.Binary.Compact0106.valid))) (.cut ⟨7,0,0,0,0,[]⟩
    (.num 5 10 TR31.Binary.Compact0047.groups TR31.Binary.Compact0047.valid) (.num 4 10 TR31.Binary.Compact0042.groups TR31.Binary.Compact0042.valid))) (.cut ⟨9,0,0,0,0,[]⟩
    (.cut ⟨7,0,0,0,0,[]⟩
    (.num 5 10 TR31.Binary.Compact0126.groups TR31.Binary.Compact0126.valid) (.pro 4)) (.cut ⟨2,0,5,0,0,[]⟩
    (.num 4 10 TR31.Binary.Compact0065.groups TR31.Binary.Compact0065.valid) (.num 3 10 TR31.Binary.Compact0003.groups TR31.Binary.Compact0003.valid)))) .bc) (.cut ⟨6,0,0,0,0,[0,3]⟩
    (.cut ⟨0,28,25,0,1,[]⟩
    (.pro 10) (.cut ⟨0,0,32,0,0,[]⟩
    .bc .bc)) (.pro 9))) (.cut ⟨19,0,0,0,0,[4,3]⟩
    (.cut ⟨13,0,2,0,24,[]⟩
    (.cut ⟨9,0,1,0,0,[6]⟩
    (.cut ⟨0,16,27,0,0,[]⟩
    (.cut ⟨5,6,0,3,0,[]⟩
    (.num 5 10 TR31.Binary.Compact0137.groups TR31.Binary.Compact0137.valid) (.pro 12)) .bc) (.cut ⟨0,0,30,0,0,[]⟩
    (.pro 28) .bc)) (.pro 36)) (.cut ⟨1,2,33,0,0,[]⟩
    (.pro 9) (.cut ⟨0,0,19,0,0,[]⟩
    (.cut ⟨0,0,16,0,0,[]⟩
    (.cut ⟨0,0,12,0,0,[]⟩
    (.pro 7) .bc) .bc) .bc)))) (.cut ⟨19,0,0,0,0,[4,3]⟩
    (.cut ⟨0,21,100,0,0,[4]⟩
    (.cut ⟨15,0,0,0,0,[]⟩
    (.cut ⟨12,0,0,0,0,[]⟩
    (.cut ⟨0,25,0,0,0,[]⟩
    (.cut ⟨6,2,0,0,0,[]⟩
    (.num 5 10 TR31.Binary.Compact0171.groups TR31.Binary.Compact0171.valid) (.num 4 10 TR31.Binary.Compact0049.groups TR31.Binary.Compact0049.valid)) .bc) (.cut ⟨2,0,9,0,0,[]⟩
    (.cut ⟨4,0,0,0,0,[]⟩
    (.num 4 10 TR31.Binary.Compact0076.groups TR31.Binary.Compact0076.valid) (.num 3 10 TR31.Binary.Compact0017.groups TR31.Binary.Compact0017.valid)) (.num 3 11 TR31.Binary.Compact0022.groups TR31.Binary.Compact0022.valid))) (.cut ⟨1,0,24,0,0,[]⟩
    (.pro 8) (.cut ⟨0,0,16,0,0,[]⟩
    (.cut ⟨0,0,12,0,0,[]⟩
    (.cut ⟨0,0,9,0,0,[]⟩
    .bc .bc) .bc) .bc))) .bc) (.cut ⟨0,0,13,0,0,[0]⟩
    (.cut ⟨1,7,26,0,0,[]⟩
    (.pro 9) (.num 3 13 TR31.Binary.Compact0186.groups TR31.Binary.Compact0186.valid)) (.cut ⟨0,0,18,0,0,[13]⟩
    (.cut ⟨0,0,14,0,0,[12]⟩
    (.pro 27) .bc) .bc))))
    (.dual (.cut ⟨30,0,0,0,18,[4]⟩
    (.cut ⟨23,0,0,0,37,[4,9]⟩
    (.cut ⟨16,0,0,0,32,[8]⟩
    (.cut ⟨0,27,33,0,3,[7]⟩
    (.cut ⟨0,18,38,0,0,[6]⟩
    (.cut ⟨9,0,0,0,0,[]⟩
    (.cut ⟨6,4,0,2,0,[]⟩
    (.num 5 10 TR31.Binary.Compact0130.groups TR31.Binary.Compact0130.valid) (.pro 12)) (.num 4 11 TR31.Binary.Compact0188.groups TR31.Binary.Compact0188.valid)) .bc) .bc) (.cut ⟨0,0,52,0,0,[]⟩
    (.pro 36) .bc)) (.cut ⟨2,0,49,0,0,[0]⟩
    (.pro 10) (.num 3 14 TR31.Binary.Compact0197.groups TR31.Binary.Compact0197.valid))) (.cut ⟨2,0,52,0,0,[0]⟩
    (.cut ⟨7,0,1,0,0,[3]⟩
    (.cut ⟨6,0,1,0,0,[3]⟩
    (.cut ⟨0,15,0,0,0,[]⟩
    (.pro 32) (.num 3 12 TR31.Binary.Compact0097.groups TR31.Binary.Compact0097.valid)) (.cut ⟨0,0,14,0,0,[]⟩
    (.cut ⟨0,0,2,0,0,[]⟩
    (.pro 24) .bc) .bc)) (.cut ⟨0,0,17,0,0,[]⟩
    (.cut ⟨0,0,5,0,0,[]⟩
    (.pro 27) .bc) .bc)) (.cut ⟨0,0,27,0,0,[]⟩
    (.cut ⟨0,0,22,0,0,[]⟩
    (.cut ⟨0,0,18,0,0,[]⟩
    (.pro 27) .bc) .bc) .bc)))) := by decide +kernel

theorem r_6_18_254 (rules : Rules) (e : Extra Node.promoteCheck) (pr : Prior 6 18) : Goal 6 18 254 :=
  fastProve rules e (fun _ => pr) test_r_6_18_254

private theorem test_r_6_18_255 : fastRoot Node.promoteCheck 6 18 255 170 85 0
    ⟨6,17,169,85,0,0,[([2107,2109,2110,4127,4143,4151,4155,4157,4158,8223,8239,8247,8251,8253,8254,16415,16431,16439,16443,16445,16446,32799,32815,32823,32827,32829,32830,65567,65583,65591,65595,65597,65598],1)]⟩ ⟨12,17,84,170,0,0,[([12159,12223,12255,12271,12279,12283,12285,12286,18431,19455,19967,20223,20351,20415,20447,20463,20471,20475,20477,20478,34815,35839,36351,36607,36735,36799,36831,36847,36855,36859,36861,36862,67583,68607,69119,69375,69503,69567,69599,69615,69623,69627,69629,69630],1)]⟩
    (.cut ⟨60,22,0,0,0,[0]⟩
    (.cut ⟨49,2,0,0,0,[10]⟩
    (.cut ⟨33,17,0,2,0,[10]⟩
    (.cut ⟨0,117,0,0,0,[10]⟩
    (.cut ⟨15,16,0,2,0,[10]⟩
    (.cut ⟨11,8,0,2,0,[10]⟩
    (.dual (.cut ⟨1,0,36,0,0,[]⟩
    .bc (.num 4 10 TR31.Binary.Compact0071.groups TR31.Binary.Compact0071.valid))) (.cut ⟨6,0,0,0,0,[3]⟩
    (.num 5 10 TR31.Binary.Compact0087.groups TR31.Binary.Compact0087.valid) (.num 4 10 TR31.Binary.Compact0040.groups TR31.Binary.Compact0040.valid))) (.cut ⟨9,0,0,0,0,[3]⟩
    (.cut ⟨6,4,0,2,0,[]⟩
    .bc (.pro 12)) (.cut ⟨2,0,6,0,0,[]⟩
    (.num 4 10 TR31.Binary.Compact0063.groups TR31.Binary.Compact0063.valid) (.num 3 10 TR31.Binary.Compact0005.groups TR31.Binary.Compact0005.valid)))) .bc) (.cut ⟨11,0,0,0,11,[3]⟩
    (.cut ⟨10,1,3,0,1,[6]⟩
    (.cut ⟨9,0,2,0,1,[5]⟩
    (.cut ⟨0,19,6,0,0,[4]⟩
    (.num 5 10 TR31.Binary.Compact0155.groups TR31.Binary.Compact0155.valid) .bc) (.num 4 11 TR31.Binary.Compact0188.groups TR31.Binary.Compact0188.valid)) (.cut ⟨0,0,26,0,0,[]⟩
    (.pro 7) .bc)) (.pro 9))) (.cut ⟨20,0,0,0,0,[]⟩
    (.cut ⟨0,22,60,0,0,[]⟩
    (.pro 40) .bc) (.cut ⟨2,0,29,0,0,[]⟩
    (.cut ⟨5,0,0,0,0,[]⟩
    (.cut ⟨5,0,0,0,0,[]⟩
    (.cut ⟨3,3,0,0,0,[]⟩
    (.num 4 10 TR31.Binary.Compact0094.groups TR31.Binary.Compact0094.valid) (.num 3 10 TR31.Binary.Compact0015.groups TR31.Binary.Compact0015.valid)) (.cut ⟨0,0,8,0,0,[]⟩
    (.pro 21) .bc)) (.cut ⟨0,0,12,0,0,[]⟩
    (.pro 3) .bc)) (.cut ⟨0,0,18,0,0,[]⟩
    (.cut ⟨0,0,15,0,0,[]⟩
    (.cut ⟨0,0,11,0,0,[]⟩
    (.pro 21) .bc) .bc) .bc)))) (.cut ⟨25,0,0,0,0,[0]⟩
    (.cut ⟨0,20,109,0,0,[9]⟩
    (.cut ⟨16,0,0,0,0,[9]⟩
    (.cut ⟨0,40,0,0,0,[9]⟩
    (.pro 7) .bc) (.cut ⟨3,0,14,0,0,[]⟩
    (.cut ⟨4,0,3,0,0,[]⟩
    (.cut ⟨4,0,1,0,0,[]⟩
    (.num 4 10 TR31.Binary.Compact0077.groups TR31.Binary.Compact0077.valid) (.num 3 10 TR31.Binary.Compact0017.groups TR31.Binary.Compact0017.valid)) (.num 3 11 TR31.Binary.Compact0027.groups TR31.Binary.Compact0027.valid)) (.num 3 12 TR31.Binary.Compact0046.groups TR31.Binary.Compact0046.valid))) .bc) (.cut ⟨3,0,29,0,0,[0]⟩
    (.cut ⟨6,0,1,0,0,[8]⟩
    (.cut ⟨6,0,0,0,0,[8]⟩
    (.cut ⟨5,0,1,0,0,[8]⟩
    (.cut ⟨4,0,1,0,1,[8]⟩
    (.num 4 10 TR31.Binary.Compact0096.groups TR31.Binary.Compact0096.valid) (.num 3 10 TR31.Binary.Compact0004.groups TR31.Binary.Compact0004.valid)) (.cut ⟨0,0,6,0,0,[]⟩
    (.pro 21) .bc)) (.cut ⟨0,0,10,0,0,[]⟩
    (.pro 24) .bc)) (.cut ⟨0,0,14,0,0,[]⟩
    (.cut ⟨0,0,3,0,0,[]⟩
    (.pro 24) .bc) .bc)) (.cut ⟨0,0,20,0,0,[13]⟩
    (.cut ⟨0,0,16,0,0,[12]⟩
    (.cut ⟨0,0,13,0,0,[11]⟩
    (.pro 5) .bc) .bc) .bc))))
    (.dual (.cut ⟨31,0,0,0,4,[14]⟩
    (.cut ⟨26,0,0,0,8,[9]⟩
    (.cut ⟨0,9,135,0,3,[8]⟩
    (.cut ⟨12,0,0,0,0,[7]⟩
    (.cut ⟨0,32,20,0,0,[]⟩
    (.cut ⟨9,0,0,0,0,[]⟩
    (.cut ⟨6,4,0,2,0,[]⟩
    (.num 5 10 TR31.Binary.Compact0147.groups TR31.Binary.Compact0147.valid) (.pro 12)) (.num 4 11 TR31.Binary.Compact0188.groups TR31.Binary.Compact0188.valid)) .bc) (.pro 36)) .bc) (.cut ⟨4,0,25,0,0,[]⟩
    (.cut ⟨6,0,2,0,0,[]⟩
    (.cut ⟨6,0,0,0,0,[]⟩
    (.cut ⟨5,0,1,0,0,[]⟩
    (.cut ⟨4,0,1,0,1,[]⟩
    (.num 4 10 TR31.Binary.Compact0095.groups TR31.Binary.Compact0095.valid) (.num 3 10 TR31.Binary.Compact0004.groups TR31.Binary.Compact0004.valid)) (.cut ⟨0,0,6,0,0,[]⟩
    (.pro 21) .bc)) (.cut ⟨0,0,10,0,0,[]⟩
    (.pro 24) .bc)) (.cut ⟨0,0,14,0,0,[]⟩
    (.cut ⟨0,0,4,0,0,[]⟩
    (.pro 24) .bc) .bc)) (.cut ⟨0,0,20,0,0,[]⟩
    (.cut ⟨0,0,16,0,0,[]⟩
    (.cut ⟨0,0,11,0,0,[]⟩
    (.pro 24) .bc) .bc) .bc))) (.cut ⟨3,0,52,0,0,[14]⟩
    (.cut ⟨7,0,0,0,0,[]⟩
    (.cut ⟨7,0,0,0,0,[]⟩
    (.cut ⟨6,0,0,0,0,[]⟩
    (.cut ⟨5,0,0,0,0,[]⟩
    (.cut ⟨3,3,0,1,0,[]⟩
    (.num 4 10 TR31.Binary.Compact0086.groups TR31.Binary.Compact0086.valid) (.pro 7)) (.cut ⟨0,0,3,0,0,[]⟩
    (.pro 21) .bc)) (.cut ⟨0,0,8,0,0,[]⟩
    (.pro 24) .bc)) (.num 3 13 TR31.Binary.Compact0183.groups TR31.Binary.Compact0183.valid)) (.cut ⟨0,0,17,0,0,[]⟩
    (.cut ⟨0,0,4,0,0,[]⟩
    (.pro 27) .bc) .bc)) (.cut ⟨0,0,20,0,10,[14]⟩
    (.cut ⟨0,0,3,0,0,[13]⟩
    (.cut ⟨0,0,15,0,0,[9]⟩
    (.cut ⟨0,0,14,0,0,[]⟩
    (.cut ⟨0,0,8,0,0,[]⟩
    (.pro 7) .bc) .bc) .bc) .bc) .bc)))) := by decide +kernel

theorem r_6_18_255 (rules : Rules) (e : Extra Node.promoteCheck) (pr : Prior 6 18) : Goal 6 18 255 :=
  fastProve rules e (fun _ => pr) test_r_6_18_255

end TR31.Forest.Compact
