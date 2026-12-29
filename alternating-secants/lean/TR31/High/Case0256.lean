module
public import TR31.Binary.Leaves0000
public import TR31.Binary.Leaves0040
public import TR31.Binary.Leaves0050
public import TR31.Binary.Leaves0080
public import TR31.Binary.Leaves0100
public import TR31.Binary.Leaves0130
public import TR31.Binary.Leaves0140
public import TR31.Binary.Leaves0150
public import TR31.Binary.Leaves0160
public import TR31.Binary.Leaves0170
public import TR31.Binary.Leaves0180
public import TR31.Binary.Leaves0190
public import TR31.Binary.Leaves0200
public import TR31.Binary.Leaves0330
public import TR31.Binary.Leaves0350
public import TR31.Binary.Leaves0370
public import TR31.Binary.Leaves0380
public import TR31.Binary.Leaves0410
public import TR31.Binary.Leaves0420
public import TR31.Binary.Leaves0430
public import TR31.Binary.Leaves0490
public import TR31.Binary.Leaves0530
public import TR31.Binary.Leaves0640
public import TR31.Binary.Leaves0650
public import TR31.Binary.Leaves0690
public import TR31.Binary.Leaves0700
public import TR31.Binary.Leaves0720
public import TR31.Binary.Leaves0740
public import TR31.Binary.Leaves0750
public import TR31.Binary.Leaves0770
public import TR31.Forest
public import TR31.ForestFast

/- Emitted by code/orbit/forest.py. -/
@[expose] public section
namespace TR31.Forest.High
set_option maxRecDepth 85000
set_option maxHeartbeats 150000000
set_option Elab.async false

private theorem test_r_7_23_2169 : fastRoot basic 7 23 2169 1509 660 0
    ⟨7,22,1509,660,0,0,[]⟩ ⟨16,22,660,1509,0,0,[]⟩
    (.cut ⟨489,134,0,67,0,[]⟩
    (.cut ⟨304,509,0,254,0,[]⟩
    (.cut ⟨247,282,0,140,0,[]⟩
    (.cut ⟨170,285,0,134,0,[]⟩
    (.cut ⟨102,330,0,165,0,[]⟩
    .bc (.cut ⟨30,0,39,0,42,[4]⟩
    .bc (.cut ⟨0,70,55,35,26,[]⟩
    (.cut ⟨0,59,2,0,1,[8]⟩
    (.cut ⟨0,36,26,18,0,[7]⟩
    (.num 5 13 TR31.Binary.Leaf0647.groups TR31.Binary.Leaf0647.valid) .bc) .bc) .bc))) .bc) .bc) .bc) .bc)
    (.cut ⟨506,754,0,279,0,[]⟩
    (.cut ⟨129,840,0,161,0,[]⟩
    (.cut ⟨25,368,0,47,0,[]⟩
    .bc (.cut ⟨25,177,0,23,0,[13]⟩
    .bc (.cut ⟨25,89,0,13,0,[12]⟩
    .bc (.cut ⟨25,43,0,0,0,[11]⟩
    .bc (.cut ⟨25,28,0,0,0,[]⟩
    .bc (.num 4 15 TR31.Binary.Leaf0498.groups TR31.Binary.Leaf0498.valid)))))) .bc) .bc) := by decide +kernel

theorem r_7_23_2169 (rules : Rules) : Goal 7 23 2169 :=
  fastProve rules plain (fun h => False.elim (h rfl)) test_r_7_23_2169

private theorem test_r_6_29_3417 : fastRoot basic 6 29 3417 2710 707 0
    ⟨6,28,2710,707,0,0,[]⟩ ⟨23,28,707,2710,0,0,[]⟩
    (.cut ⟨576,152,0,61,0,[]⟩
    (.cut ⟨403,563,0,278,0,[]⟩
    (.cut ⟨340,485,0,242,0,[]⟩
    (.cut ⟨314,274,0,134,0,[]⟩
    (.cut ⟨220,433,0,216,0,[]⟩
    (.cut ⟨222,168,0,77,0,[]⟩
    (.cut ⟨137,355,0,177,0,[]⟩
    (.cut ⟨138,163,0,78,0,[]⟩
    .bc (.cut ⟨4,7,244,2,58,[3]⟩
    (.cut ⟨38,0,0,0,0,[12]⟩
    (.cut ⟨0,120,29,60,0,[]⟩
    (.cut ⟨30,0,0,0,14,[]⟩
    (.cut ⟨23,0,0,0,0,[9]⟩
    (.cut ⟨0,53,15,9,0,[]⟩
    (.cut ⟨15,0,0,0,0,[]⟩
    (.num 5 13 TR31.Binary.Leaf0654.groups TR31.Binary.Leaf0654.valid) (.num 4 13 TR31.Binary.Leaf0209.groups TR31.Binary.Leaf0209.valid)) .bc) (.num 4 15 TR31.Binary.Leaf0384.groups TR31.Binary.Leaf0384.valid)) (.cut ⟨10,0,0,0,0,[]⟩
    (.num 4 15 TR31.Binary.Leaf0417.groups TR31.Binary.Leaf0417.valid) (.num 3 15 TR31.Binary.Leaf0001.groups TR31.Binary.Leaf0001.valid))) .bc) (.cut ⟨0,0,125,0,0,[]⟩
    (.cut ⟨11,0,0,0,12,[]⟩
    (.cut ⟨0,5,2,0,1,[10]⟩
    (.num 4 15 TR31.Binary.Leaf0330.groups TR31.Binary.Leaf0330.valid) .bc) (.num 3 16 TR31.Binary.Leaf0052.groups TR31.Binary.Leaf0052.valid)) .bc)) .bc)) .bc) .bc) .bc) .bc) .bc) .bc) .bc)
    (.cut ⟨609,1806,0,870,0,[]⟩
    (.cut ⟨80,1288,0,0,0,[]⟩
    (.num 3 26 TR31.Binary.Leaf0182.groups TR31.Binary.Leaf0182.valid) .bc) .bc) := by decide +kernel

theorem r_6_29_3417 (rules : Rules) : Goal 6 29 3417 :=
  fastProve rules plain (fun h => False.elim (h rfl)) test_r_6_29_3417

private theorem test_r_10_20_1830 : fastRoot basic 10 20 1830 915 915 0
    ⟨10,19,914,915,0,0,[([9207,9211,9213,9214,16895,17151,17279,17343,17375,17391,17399,17403,17405,17406,33279,33535,33663,33727,33759,33775,33783,33787,33789,33790,66047,66303,66431,66495,66527,66543,66551,66555,66557,66558,131583,131839,131967,132031,132063,132079,132087,132091,132093,132094,262655,262911,263039,263103,263135,263151,263159,263163,263165,263166],1)]⟩ ⟨10,19,914,915,0,0,[([9207,9211,9213,9214,16895,17151,17279,17343,17375,17391,17399,17403,17405,17406,33279,33535,33663,33727,33759,33775,33783,33787,33789,33790,66047,66303,66431,66495,66527,66543,66551,66555,66557,66558,131583,131839,131967,132031,132063,132079,132087,132091,132093,132094,262655,262911,263039,263103,263135,263151,263159,263163,263165,263166],1)]⟩
    (.cut ⟨513,187,0,64,0,[14]⟩
    (.cut ⟨228,620,0,310,0,[14]⟩
    (.cut ⟨110,424,0,212,0,[14]⟩
    .bc .bc) .bc) (.cut ⟨252,0,268,0,67,[7]⟩
    .bc (.cut ⟨118,32,264,16,126,[]⟩
    .bc (.cut ⟨61,0,132,0,133,[5]⟩
    .bc (.cut ⟨40,0,0,0,20,[]⟩
    (.cut ⟨21,28,0,14,40,[6]⟩
    .bc (.num 5 13 TR31.Binary.Leaf0748.groups TR31.Binary.Leaf0748.valid)) (.cut ⟨16,0,0,0,0,[]⟩
    (.num 5 13 TR31.Binary.Leaf0720.groups TR31.Binary.Leaf0720.valid) (.num 4 13 TR31.Binary.Leaf0195.groups TR31.Binary.Leaf0195.valid)))))))
    (.cut ⟨513,187,0,64,0,[14]⟩
    (.cut ⟨228,620,0,310,0,[14]⟩
    (.cut ⟨110,424,0,212,0,[14]⟩
    .bc .bc) .bc) (.cut ⟨252,0,268,0,67,[7]⟩
    .bc (.cut ⟨118,32,264,16,126,[]⟩
    .bc (.cut ⟨61,0,132,0,133,[5]⟩
    .bc (.cut ⟨40,0,0,0,20,[]⟩
    (.cut ⟨21,28,0,14,40,[6]⟩
    .bc (.num 5 13 TR31.Binary.Leaf0748.groups TR31.Binary.Leaf0748.valid)) (.cut ⟨16,0,0,0,0,[]⟩
    (.num 5 13 TR31.Binary.Leaf0720.groups TR31.Binary.Leaf0720.valid) (.num 4 13 TR31.Binary.Leaf0195.groups TR31.Binary.Leaf0195.valid))))))) := by decide +kernel

theorem r_10_20_1830 (rules : Rules) : Goal 10 20 1830 :=
  fastProve rules plain (fun h => False.elim (h rfl)) test_r_10_20_1830

private theorem test_r_6_27_2331 : fastRoot basic 6 27 2331 1813 518 0
    ⟨6,26,1812,518,0,0,[([567,571,573,574,1055,1071,1079,1083,1085,1086,2079,2095,2103,2107,2109,2110,4127,4143,4151,4155,4157,4158,8223,8239,8247,8251,8253,8254,16415,16431,16439,16443,16445,16446,32799,32815,32823,32827,32829,32830,65567,65583,65591,65595,65597,65598,131103,131119,131127,131131,131133,131134,262175,262191,262199,262203,262205,262206,524319,524335,524343,524347,524349,524350,1048607,1048623,1048631,1048635,1048637,1048638,2097183,2097199,2097207,2097211,2097213,2097214,4194335,4194351,4194359,4194363,4194365,4194366,8388639,8388655,8388663,8388667,8388669,8388670,16777247,16777263,16777271,16777275,16777277,16777278,33554463,33554479,33554487,33554491,33554493,33554494],1)]⟩ ⟨21,26,517,1813,0,0,[([4161535,4177919,4186111,4190207,4192255,4193279,4193791,4194047,4194175,4194239,4194271,4194287,4194295,4194299,4194301,4194302,5242879,5767167,6029311,6160383,6225919,6258687,6275071,6283263,6287359,6289407,6290431,6290943,6291199,6291327,6291391,6291423,6291439,6291447,6291451,6291453,6291454,9437183,9961471,10223615,10354687,10420223,10452991,10469375,10477567,10481663,10483711,10484735,10485247,10485503,10485631,10485695,10485727,10485743,10485751,10485755,10485757,10485758,17825791,18350079,18612223,18743295,18808831,18841599,18857983,18866175,18870271,18872319,18873343,18873855,18874111,18874239,18874303,18874335,18874351,18874359,18874363,18874365,18874366,34603007,35127295,35389439,35520511,35586047,35618815,35635199,35643391,35647487,35649535,35650559,35651071,35651327,35651455,35651519,35651551,35651567,35651575,35651579,35651581,35651582],1)]⟩
    (.cut ⟨417,104,0,38,0,[0]⟩
    (.cut ⟨313,277,0,131,0,[8]⟩
    (.cut ⟨220,431,0,212,0,[8]⟩
    (.cut ⟨221,171,0,82,0,[8]⟩
    (.cut ⟨137,353,0,176,0,[8]⟩
    (.cut ⟨118,245,0,103,0,[8]⟩
    (.cut ⟨92,181,0,59,0,[8]⟩
    (.cut ⟨97,54,0,12,0,[8]⟩
    (.cut ⟨63,105,0,37,0,[8]⟩
    (.cut ⟨54,56,0,28,0,[8]⟩
    (.cut ⟨0,225,0,112,0,[8]⟩
    (.cut ⟨36,0,0,0,0,[8]⟩
    (.cut ⟨26,0,0,0,0,[8]⟩
    (.cut ⟨18,5,0,2,0,[8]⟩
    .bc (.num 5 12 TR31.Binary.Leaf0539.groups TR31.Binary.Leaf0539.valid)) (.num 5 13 TR31.Binary.Leaf0693.groups TR31.Binary.Leaf0693.valid)) (.cut ⟨16,0,0,0,0,[]⟩
    (.num 5 13 TR31.Binary.Leaf0775.groups TR31.Binary.Leaf0775.valid) (.num 4 13 TR31.Binary.Leaf0191.groups TR31.Binary.Leaf0191.valid))) .bc) (.cut ⟨18,0,0,0,39,[3]⟩
    (.cut ⟨0,46,0,23,0,[8]⟩
    (.cut ⟨16,0,0,0,0,[]⟩
    (.num 5 13 TR31.Binary.Leaf0774.groups TR31.Binary.Leaf0774.valid) (.num 4 13 TR31.Binary.Leaf0191.groups TR31.Binary.Leaf0191.valid)) .bc) (.num 4 15 TR31.Binary.Leaf0423.groups TR31.Binary.Leaf0423.valid))) (.cut ⟨0,15,134,7,0,[3]⟩
    (.cut ⟨23,0,0,0,0,[]⟩
    (.cut ⟨0,69,0,0,0,[]⟩
    (.cut ⟨15,3,0,0,0,[]⟩
    (.num 5 13 TR31.Binary.Leaf0703.groups TR31.Binary.Leaf0703.valid) (.num 4 13 TR31.Binary.Leaf0199.groups TR31.Binary.Leaf0199.valid)) .bc) (.num 4 15 TR31.Binary.Leaf0379.groups TR31.Binary.Leaf0379.valid)) .bc)) (.cut ⟨35,0,0,0,17,[3]⟩
    (.cut ⟨0,38,163,0,0,[10]⟩
    (.cut ⟨25,0,0,0,8,[]⟩
    (.cut ⟨0,64,0,0,0,[8]⟩
    (.cut ⟨16,0,3,0,3,[]⟩
    (.num 5 13 TR31.Binary.Leaf0755.groups TR31.Binary.Leaf0755.valid) (.num 4 13 TR31.Binary.Leaf0195.groups TR31.Binary.Leaf0195.valid)) .bc) (.num 4 15 TR31.Binary.Leaf0356.groups TR31.Binary.Leaf0356.valid)) .bc) (.cut ⟨0,9,62,0,0,[]⟩
    (.cut ⟨9,1,0,0,0,[]⟩
    (.num 4 15 TR31.Binary.Leaf0335.groups TR31.Binary.Leaf0335.valid) (.num 3 15 TR31.Binary.Leaf0007.groups TR31.Binary.Leaf0007.valid)) .bc))) .bc) .bc) .bc) .bc) .bc) .bc) (.cut ⟨69,0,465,0,0,[0,3]⟩
    .bc (.cut ⟨0,19,237,9,71,[0]⟩
    (.cut ⟨0,0,217,0,33,[6,17]⟩
    (.cut ⟨0,9,111,0,55,[6,16]⟩
    (.cut ⟨0,10,34,0,0,[6,15]⟩
    (.cut ⟨15,0,0,0,2,[6]⟩
    (.cut ⟨13,0,0,0,18,[6,13]⟩
    (.cut ⟨0,24,8,0,4,[6,12]⟩
    (.cut ⟨10,1,0,0,0,[6,11]⟩
    (.cut ⟨9,1,0,0,6,[6]⟩
    (.num 4 15 TR31.Binary.Leaf0388.groups TR31.Binary.Leaf0388.valid) (.num 3 15 TR31.Binary.Leaf0005.groups TR31.Binary.Leaf0005.valid)) (.num 3 16 TR31.Binary.Leaf0057.groups TR31.Binary.Leaf0057.valid)) .bc) (.num 3 18 TR31.Binary.Leaf0130.groups TR31.Binary.Leaf0130.valid)) (.num 3 19 TR31.Binary.Leaf0151.groups TR31.Binary.Leaf0151.valid)) .bc) .bc) .bc) (.num 3 23 TR31.Binary.Leaf0177.groups TR31.Binary.Leaf0177.valid))))
    (.cut ⟨430,1208,0,1,0,[22]⟩
    (.cut ⟨87,652,0,86,0,[22]⟩
    (.num 3 24 TR31.Binary.Leaf0179.groups TR31.Binary.Leaf0179.valid) (.cut ⟨87,240,0,34,0,[18]⟩
    .bc (.cut ⟨87,129,0,0,0,[17]⟩
    .bc (.cut ⟨68,163,0,13,0,[]⟩
    (.num 3 21 TR31.Binary.Leaf0174.groups TR31.Binary.Leaf0174.valid) (.cut ⟨68,62,0,31,0,[15]⟩
    .bc (.cut ⟨56,6,0,0,0,[14]⟩
    (.num 3 19 TR31.Binary.Leaf0163.groups TR31.Binary.Leaf0163.valid) (.cut ⟨43,37,12,17,0,[]⟩
    (.num 3 18 TR31.Binary.Leaf0140.groups TR31.Binary.Leaf0140.valid) (.cut ⟨43,1,0,0,0,[12]⟩
    .bc (.cut ⟨33,12,0,2,0,[]⟩
    (.num 3 16 TR31.Binary.Leaf0089.groups TR31.Binary.Leaf0089.valid) (.cut ⟨24,7,10,1,0,[10]⟩
    (.num 3 15 TR31.Binary.Leaf0043.groups TR31.Binary.Leaf0043.valid) (.num 4 15 TR31.Binary.Leaf0438.groups TR31.Binary.Leaf0438.valid))))))))))) (.cut ⟨348,1206,0,435,44,[18]⟩
    (.cut ⟨82,245,0,31,0,[2]⟩
    .bc (.cut ⟨82,91,22,45,0,[17]⟩
    .bc (.cut ⟨82,16,0,8,0,[16]⟩
    .bc (.cut ⟨66,45,0,7,0,[15]⟩
    (.num 3 20 TR31.Binary.Leaf0171.groups TR31.Binary.Leaf0171.valid) (.cut ⟨52,39,16,19,0,[14]⟩
    (.num 3 19 TR31.Binary.Leaf0162.groups TR31.Binary.Leaf0162.valid) (.cut ⟨41,1,30,0,0,[13]⟩
    (.num 3 18 TR31.Binary.Leaf0146.groups TR31.Binary.Leaf0146.valid) (.cut ⟨41,13,10,5,0,[]⟩
    (.num 3 17 TR31.Binary.Leaf0105.groups TR31.Binary.Leaf0105.valid) (.cut ⟨31,2,10,1,0,[11]⟩
    (.num 3 16 TR31.Binary.Leaf0088.groups TR31.Binary.Leaf0088.valid) (.cut ⟨22,3,20,1,0,[10]⟩
    (.num 3 15 TR31.Binary.Leaf0041.groups TR31.Binary.Leaf0041.valid) (.num 4 15 TR31.Binary.Leaf0429.groups TR31.Binary.Leaf0429.valid)))))))))) .bc)) := by decide +kernel

theorem r_6_27_2331 (rules : Rules) : Goal 6 27 2331 :=
  fastProve rules plain (fun h => False.elim (h rfl)) test_r_6_27_2331

end TR31.Forest.High
