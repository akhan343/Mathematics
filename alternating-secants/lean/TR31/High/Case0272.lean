module
public import TR31.Binary.Leaves0000
public import TR31.Binary.Leaves0010
public import TR31.Binary.Leaves0020
public import TR31.Binary.Leaves0030
public import TR31.Binary.Leaves0040
public import TR31.Binary.Leaves0050
public import TR31.Binary.Leaves0060
public import TR31.Binary.Leaves0070
public import TR31.Binary.Leaves0080
public import TR31.Binary.Leaves0090
public import TR31.Binary.Leaves0100
public import TR31.Binary.Leaves0110
public import TR31.Binary.Leaves0120
public import TR31.Binary.Leaves0130
public import TR31.Binary.Leaves0140
public import TR31.Binary.Leaves0150
public import TR31.Binary.Leaves0160
public import TR31.Binary.Leaves0170
public import TR31.Binary.Leaves0180
public import TR31.Binary.Leaves0190
public import TR31.Binary.Leaves0200
public import TR31.Binary.Leaves0210
public import TR31.Binary.Leaves0230
public import TR31.Binary.Leaves0240
public import TR31.Binary.Leaves0250
public import TR31.Binary.Leaves0260
public import TR31.Binary.Leaves0270
public import TR31.Binary.Leaves0300
public import TR31.Binary.Leaves0320
public import TR31.Binary.Leaves0330
public import TR31.Binary.Leaves0340
public import TR31.Binary.Leaves0350
public import TR31.Binary.Leaves0360
public import TR31.Binary.Leaves0370
public import TR31.Binary.Leaves0380
public import TR31.Binary.Leaves0400
public import TR31.Binary.Leaves0410
public import TR31.Binary.Leaves0420
public import TR31.Binary.Leaves0430
public import TR31.Binary.Leaves0440
public import TR31.Binary.Leaves0450
public import TR31.Binary.Leaves0460
public import TR31.Binary.Leaves0470
public import TR31.Binary.Leaves0480
public import TR31.Binary.Leaves0500
public import TR31.Binary.Leaves0540
public import TR31.Binary.Leaves0630
public import TR31.Binary.Leaves0640
public import TR31.Binary.Leaves0670
public import TR31.Binary.Leaves0680
public import TR31.Binary.Leaves0690
public import TR31.Binary.Leaves0700
public import TR31.Binary.Leaves0710
public import TR31.Binary.Leaves0720
public import TR31.Binary.Leaves0760
public import TR31.Binary.Leaves0770
public import TR31.Binary.Leaves0780
public import TR31.Binary.Leaves0790
public import TR31.Binary.Leaves0810
public import TR31.Binary.Leaves0830
public import TR31.Binary.Leaves0860
public import TR31.Binary.Leaves0880
public import TR31.Binary.Leaves0950
public import TR31.Forest
public import TR31.ForestFast

/- Emitted by code/orbit/forest.py. -/
@[expose] public section
namespace TR31.Forest.High
set_option maxRecDepth 85000
set_option maxHeartbeats 150000000
set_option Elab.async false

private theorem test_r_6_26_1903 : fastRoot basic 6 26 1903 1460 439 2
    ⟨6,25,1460,439,0,0,[([63,95,111,119,123,125,126,159,175,183,187,189,190,207,215,219,221,222,231,235,237,238,287,303,311,315,317,318,335,399,455,459,461,462,543,559,567,571,573,574,591,655,711,715,717,718,1055,1071,1079,1083,1085,1086,1103,1167,1223,1227,1229,1230,2079,2095,2103,2107,2109,2110,2127,2191,2247,2251,2253,2254,4127,4143,4151,4155,4157,4158,4175,4239,4295,4299,4301,4302,8223,8239,8247,8251,8253,8254,8271,8335,8391,8395,8397,8398,16415,16431,16439,16443,16445,16446,16463,16527,16583,16587,16589,16590,32799,32815,32823,32827,32829,32830,32847,32911,32967,32971,32973,32974,65567,65583,65591,65595,65597,65598,65615,65679,65735,65739,65741,65742,131103,131119,131127,131131,131133,131134,131151,131215,131271,131275,131277,131278,262175,262191,262199,262203,262205,262206,262223,262287,262343,262347,262349,262350,524319,524335,524343,524347,524349,524350,524367,524431,524487,524491,524493,524494,1048607,1048623,1048631,1048635,1048637,1048638,1048655,1048719,1048775,1048779,1048781,1048782,2097183,2097199,2097207,2097211,2097213,2097214,2097231,2097295,2097351,2097355,2097357,2097358,4194335,4194351,4194359,4194363,4194365,4194366,4194383,4194447,4194503,4194507,4194509,4194510,8388639,8388655,8388663,8388667,8388669,8388670,8388687,8388751,8388807,8388811,8388813,8388814,16777247,16777263,16777271,16777275,16777277,16777278,16777295,16777359,16777415,16777419,16777421,16777422],1),([461,462,543,559,567,571,573,574,591,655,711,715,717,718,1055,1071,1079,1083,1085,1086,1103,1167,1223,1227,1229,1230,2079,2095,2103,2107,2109,2110,2127,2191,2247,2251,2253,2254,4127,4143,4151,4155,4157,4158,4175,4239,4295,4299,4301,4302,8223,8239,8247,8251,8253,8254,8271,8335,8391,8395,8397,8398,16415,16431,16439,16443,16445,16446,16463,16527,16583,16587,16589,16590,32799,32815,32823,32827,32829,32830,32847,32911,32967,32971,32973,32974,65567,65583,65591,65595,65597,65598,65615,65679,65735,65739,65741,65742,131103,131119,131127,131131,131133,131134,131151,131215,131271,131275,131277,131278,262175,262191,262199,262203,262205,262206,262223,262287,262343,262347,262349,262350,524319,524335,524343,524347,524349,524350,524367,524431,524487,524491,524493,524494,1048607,1048623,1048631,1048635,1048637,1048638,1048655,1048719,1048775,1048779,1048781,1048782,2097183,2097199,2097207,2097211,2097213,2097214,2097231,2097295,2097351,2097355,2097357,2097358,4194335,4194351,4194359,4194363,4194365,4194366,4194383,4194447,4194503,4194507,4194509,4194510,8388639,8388655,8388663,8388667,8388669,8388670,8388687,8388751,8388807,8388811,8388813,8388814,16777247,16777263,16777271,16777275,16777277,16777278,16777295,16777359,16777415,16777419,16777421,16777422],1)]⟩ ⟨20,25,439,1460,0,0,[([33554225,33554226,33554228,33554232,33554257,33554273,33554288,33554321,33554337,33554352,33554369,33554370,33554372,33554376,33554384,33554400],1),([33554226,33554228,33554232,33554257,33554273,33554288,33554321,33554337,33554352,33554369,33554370,33554372,33554376,33554384,33554400],1)]⟩
    (.cut ⟨338,146,0,71,0,[4,6]⟩
    (.cut ⟨264,208,0,104,0,[5,4]⟩
    (.cut ⟨184,343,0,171,0,[4,4]⟩
    (.cut ⟨172,178,0,35,0,[6]⟩
    (.cut ⟨115,261,0,130,0,[6]⟩
    (.cut ⟨94,188,0,10,0,[6]⟩
    (.cut ⟨97,56,0,26,0,[6]⟩
    (.cut ⟨63,106,0,50,0,[6]⟩
    (.cut ⟨52,58,0,29,0,[6]⟩
    (.cut ⟨0,223,0,0,0,[6]⟩
    (.cut ⟨36,2,0,1,0,[6]⟩
    (.cut ⟨26,2,0,1,0,[6]⟩
    (.cut ⟨0,80,0,0,0,[6]⟩
    (.num 6 12 TR31.Binary.Leaf0951.groups TR31.Binary.Leaf0951.valid) .bc) (.num 5 13 TR31.Binary.Leaf0676.groups TR31.Binary.Leaf0676.valid)) (.cut ⟨16,0,0,0,0,[3]⟩
    (.num 5 13 TR31.Binary.Leaf0767.groups TR31.Binary.Leaf0767.valid) (.num 4 13 TR31.Binary.Leaf0185.groups TR31.Binary.Leaf0185.valid))) .bc) (.cut ⟨18,0,0,0,37,[3]⟩
    (.cut ⟨0,47,3,23,0,[8]⟩
    (.cut ⟨17,0,0,0,1,[]⟩
    (.num 5 13 TR31.Binary.Leaf0798.groups TR31.Binary.Leaf0798.valid) (.num 4 13 TR31.Binary.Leaf0184.groups TR31.Binary.Leaf0184.valid)) .bc) (.num 4 15 TR31.Binary.Leaf0422.groups TR31.Binary.Leaf0422.valid))) (.cut ⟨0,3,133,1,0,[3]⟩
    (.cut ⟨23,0,0,0,0,[]⟩
    (.cut ⟨0,69,0,0,0,[]⟩
    (.cut ⟨15,3,0,0,0,[]⟩
    (.num 5 13 TR31.Binary.Leaf0703.groups TR31.Binary.Leaf0703.valid) (.num 4 13 TR31.Binary.Leaf0199.groups TR31.Binary.Leaf0199.valid)) .bc) (.num 4 15 TR31.Binary.Leaf0379.groups TR31.Binary.Leaf0379.valid)) .bc)) (.cut ⟨31,2,0,1,14,[3]⟩
    (.cut ⟨0,29,168,14,0,[10]⟩
    (.cut ⟨25,0,0,0,5,[]⟩
    (.cut ⟨0,55,2,27,0,[8]⟩
    (.cut ⟨15,0,3,0,0,[]⟩
    (.num 5 13 TR31.Binary.Leaf0684.groups TR31.Binary.Leaf0684.valid) (.num 4 13 TR31.Binary.Leaf0210.groups TR31.Binary.Leaf0210.valid)) .bc) (.num 4 15 TR31.Binary.Leaf0358.groups TR31.Binary.Leaf0358.valid)) .bc) (.cut ⟨0,23,15,0,25,[2]⟩
    (.cut ⟨6,2,0,0,0,[10]⟩
    (.num 4 15 TR31.Binary.Leaf0352.groups TR31.Binary.Leaf0352.valid) (.num 3 15 TR31.Binary.Leaf0023.groups TR31.Binary.Leaf0023.valid)) .bc))) .bc) .bc) .bc) .bc) .bc) (.cut ⟨58,2,224,0,265,[4,0,3]⟩
    .bc (.cut ⟨20,0,0,0,2,[0,0]⟩
    (.cut ⟨0,0,250,0,35,[5,16]⟩
    (.cut ⟨0,18,91,0,45,[5,15]⟩
    (.cut ⟨0,25,18,0,9,[5,14]⟩
    (.cut ⟨0,25,22,0,11,[5,13]⟩
    (.cut ⟨0,13,5,0,2,[5,12]⟩
    (.cut ⟨10,0,6,0,2,[5,11]⟩
    (.cut ⟨0,17,2,0,1,[5,10]⟩
    (.num 4 15 TR31.Binary.Leaf0326.groups TR31.Binary.Leaf0326.valid) .bc) (.num 3 16 TR31.Binary.Leaf0062.groups TR31.Binary.Leaf0062.valid)) .bc) .bc) .bc) .bc) .bc) (.num 3 22 TR31.Binary.Leaf0176.groups TR31.Binary.Leaf0176.valid))))
    (.cut ⟨353,1168,0,421,0,[4,4]⟩
    (.cut ⟨86,322,0,57,0,[0]⟩
    .bc (.cut ⟨86,104,0,0,0,[3,17]⟩
    .bc (.cut ⟨67,161,0,15,0,[3]⟩
    (.num 3 21 TR31.Binary.Leaf0173.groups TR31.Binary.Leaf0173.valid) (.cut ⟨67,65,0,32,0,[15]⟩
    .bc (.cut ⟨55,8,0,1,0,[14]⟩
    (.num 3 19 TR31.Binary.Leaf0164.groups TR31.Binary.Leaf0164.valid) (.cut ⟨42,38,12,7,0,[13]⟩
    (.num 3 18 TR31.Binary.Leaf0140.groups TR31.Binary.Leaf0140.valid) (.cut ⟨42,12,0,6,0,[12]⟩
    .bc (.cut ⟨32,5,0,0,0,[11]⟩
    (.num 3 16 TR31.Binary.Leaf0090.groups TR31.Binary.Leaf0090.valid) (.cut ⟨23,6,10,0,0,[]⟩
    (.num 3 15 TR31.Binary.Leaf0044.groups TR31.Binary.Leaf0044.valid) (.num 4 15 TR31.Binary.Leaf0439.groups TR31.Binary.Leaf0439.valid)))))))))) (.cut ⟨314,0,77,0,4,[0,4,17]⟩
    .bc (.cut ⟨286,84,23,42,19,[1,3]⟩
    .bc (.cut ⟨219,0,51,0,0,[15]⟩
    (.cut ⟨67,46,0,2,0,[]⟩
    .bc (.cut ⟨52,42,0,18,0,[14]⟩
    (.num 3 19 TR31.Binary.Leaf0160.groups TR31.Binary.Leaf0160.valid) (.cut ⟨40,4,15,1,0,[13]⟩
    (.num 3 18 TR31.Binary.Leaf0144.groups TR31.Binary.Leaf0144.valid) (.cut ⟨40,10,13,5,0,[12]⟩
    .bc (.cut ⟨30,0,13,0,0,[11]⟩
    (.num 3 16 TR31.Binary.Leaf0087.groups TR31.Binary.Leaf0087.valid) (.cut ⟨30,2,0,1,0,[]⟩
    (.num 3 15 TR31.Binary.Leaf0025.groups TR31.Binary.Leaf0025.valid) (.num 4 15 TR31.Binary.Leaf0484.groups TR31.Binary.Leaf0484.valid))))))) (.cut ⟨159,42,118,21,0,[]⟩
    (.cut ⟨60,0,0,0,0,[]⟩
    .bc (.cut ⟨47,0,0,0,0,[]⟩
    (.num 3 18 TR31.Binary.Leaf0141.groups TR31.Binary.Leaf0141.valid) (.cut ⟨35,0,13,0,0,[]⟩
    (.num 3 17 TR31.Binary.Leaf0116.groups TR31.Binary.Leaf0116.valid) (.cut ⟨35,0,0,0,0,[]⟩
    .bc (.cut ⟨26,0,0,0,0,[]⟩
    (.num 3 15 TR31.Binary.Leaf0042.groups TR31.Binary.Leaf0042.valid) (.num 4 15 TR31.Binary.Leaf0459.groups TR31.Binary.Leaf0459.valid)))))) (.cut ⟨159,0,0,0,89,[13]⟩
    .bc (.cut ⟨116,21,0,10,0,[]⟩
    (.cut ⟨30,116,0,1,0,[]⟩
    (.num 3 17 TR31.Binary.Leaf0112.groups TR31.Binary.Leaf0112.valid) (.cut ⟨30,57,1,28,0,[11]⟩
    .bc (.cut ⟨24,0,0,0,0,[10]⟩
    (.num 3 15 TR31.Binary.Leaf0034.groups TR31.Binary.Leaf0034.valid) (.num 4 15 TR31.Binary.Leaf0471.groups TR31.Binary.Leaf0471.valid)))) (.cut ⟨81,0,43,0,0,[11]⟩
    (.cut ⟨35,0,0,0,0,[]⟩
    .bc (.cut ⟨26,0,0,0,0,[]⟩
    (.num 3 15 TR31.Binary.Leaf0042.groups TR31.Binary.Leaf0042.valid) (.num 4 15 TR31.Binary.Leaf0459.groups TR31.Binary.Leaf0459.valid))) (.cut ⟨51,7,78,2,0,[]⟩
    (.cut ⟨20,54,0,5,0,[]⟩
    (.num 3 15 TR31.Binary.Leaf0036.groups TR31.Binary.Leaf0036.valid) (.num 4 15 TR31.Binary.Leaf0450.groups TR31.Binary.Leaf0450.valid)) (.cut ⟨51,1,22,0,0,[9]⟩
    .bc (.cut ⟨31,3,22,1,0,[]⟩
    (.num 4 14 TR31.Binary.Leaf0302.groups TR31.Binary.Leaf0302.valid) (.cut ⟨31,0,0,0,9,[7]⟩
    .bc (.num 5 13 TR31.Binary.Leaf0884.groups TR31.Binary.Leaf0884.valid))))))))))))) := by decide +kernel

theorem r_6_26_1903 (rules : Rules) : Goal 6 26 1903 :=
  fastProve rules plain (fun h => False.elim (h rfl)) test_r_6_26_1903

private theorem test_r_6_21_597 : fastRoot basic 6 21 597 426 171 0
    ⟨6,20,425,171,0,0,[([311,315,317,318,543,559,567,571,573,574,1055,1071,1079,1083,1085,1086,2079,2095,2103,2107,2109,2110,4127,4143,4151,4155,4157,4158,8223,8239,8247,8251,8253,8254,16415,16431,16439,16443,16445,16446,32799,32815,32823,32827,32829,32830,65567,65583,65591,65595,65597,65598,131103,131119,131127,131131,131133,131134,262175,262191,262199,262203,262205,262206,524319,524335,524343,524347,524349,524350],1)]⟩ ⟨15,20,170,426,0,0,[([290815,292863,293887,294399,294655,294783,294847,294879,294895,294903,294907,294909,294910,540671,548863,552959,555007,556031,556543,556799,556927,556991,557023,557039,557047,557051,557053,557054],1)]⟩
    (.cut ⟨129,34,0,12,0,[0]⟩
    (.cut ⟨98,51,0,18,0,[7]⟩
    (.cut ⟨63,104,0,37,0,[7]⟩
    (.cut ⟨54,54,0,27,0,[7]⟩
    (.cut ⟨0,226,0,82,0,[7]⟩
    (.cut ⟨36,0,0,0,0,[7]⟩
    (.cut ⟨26,0,0,0,0,[7]⟩
    (.cut ⟨0,80,0,0,0,[7]⟩
    (.num 6 12 TR31.Binary.Leaf0952.groups TR31.Binary.Leaf0952.valid) .bc) (.num 5 13 TR31.Binary.Leaf0694.groups TR31.Binary.Leaf0694.valid)) (.cut ⟨16,0,0,0,0,[]⟩
    (.num 5 13 TR31.Binary.Leaf0776.groups TR31.Binary.Leaf0776.valid) (.num 4 13 TR31.Binary.Leaf0191.groups TR31.Binary.Leaf0191.valid))) .bc) (.cut ⟨19,0,0,0,11,[3]⟩
    (.cut ⟨0,23,59,11,0,[8]⟩
    (.cut ⟨16,0,0,0,5,[]⟩
    (.num 5 13 TR31.Binary.Leaf0780.groups TR31.Binary.Leaf0780.valid) (.num 4 13 TR31.Binary.Leaf0190.groups TR31.Binary.Leaf0190.valid)) .bc) (.num 4 15 TR31.Binary.Leaf0419.groups TR31.Binary.Leaf0419.valid))) (.cut ⟨0,15,135,7,0,[3]⟩
    (.cut ⟨23,0,0,0,0,[]⟩
    (.cut ⟨0,69,0,0,0,[]⟩
    (.cut ⟨15,3,0,0,0,[]⟩
    (.num 5 13 TR31.Binary.Leaf0702.groups TR31.Binary.Leaf0702.valid) (.num 4 13 TR31.Binary.Leaf0199.groups TR31.Binary.Leaf0199.valid)) .bc) (.num 4 15 TR31.Binary.Leaf0379.groups TR31.Binary.Leaf0379.valid)) .bc)) (.cut ⟨33,0,0,0,39,[3]⟩
    (.cut ⟨0,66,60,33,0,[10]⟩
    (.cut ⟨26,0,0,0,0,[]⟩
    (.cut ⟨0,24,99,0,0,[]⟩
    (.cut ⟨16,0,0,0,0,[]⟩
    (.num 5 13 TR31.Binary.Leaf0727.groups TR31.Binary.Leaf0727.valid) (.num 4 13 TR31.Binary.Leaf0194.groups TR31.Binary.Leaf0194.valid)) .bc) (.num 4 15 TR31.Binary.Leaf0346.groups TR31.Binary.Leaf0346.valid)) .bc) (.cut ⟨0,9,65,0,0,[]⟩
    (.cut ⟨9,0,0,0,0,[]⟩
    (.num 4 15 TR31.Binary.Leaf0363.groups TR31.Binary.Leaf0363.valid) (.num 3 15 TR31.Binary.Leaf0012.groups TR31.Binary.Leaf0012.valid)) .bc))) (.cut ⟨41,3,0,0,5,[0,3]⟩
    (.cut ⟨0,30,286,0,0,[6,11]⟩
    (.cut ⟨30,0,2,0,1,[6]⟩
    (.cut ⟨0,60,0,24,0,[6,9]⟩
    (.cut ⟨19,0,2,0,0,[6]⟩
    (.cut ⟨15,2,0,1,0,[6]⟩
    (.num 5 13 TR31.Binary.Leaf0714.groups TR31.Binary.Leaf0714.valid) (.num 4 13 TR31.Binary.Leaf0197.groups TR31.Binary.Leaf0197.valid)) (.num 4 14 TR31.Binary.Leaf0278.groups TR31.Binary.Leaf0278.valid)) .bc) (.cut ⟨10,0,0,0,5,[]⟩
    (.num 4 15 TR31.Binary.Leaf0412.groups TR31.Binary.Leaf0412.valid) (.num 3 15 TR31.Binary.Leaf0001.groups TR31.Binary.Leaf0001.valid))) .bc) (.cut ⟨0,8,88,0,0,[0]⟩
    (.cut ⟨10,2,0,0,0,[5]⟩
    (.cut ⟨9,0,0,0,0,[5]⟩
    (.num 4 15 TR31.Binary.Leaf0387.groups TR31.Binary.Leaf0387.valid) (.num 3 15 TR31.Binary.Leaf0010.groups TR31.Binary.Leaf0010.valid)) (.num 3 16 TR31.Binary.Leaf0056.groups TR31.Binary.Leaf0056.valid)) (.num 3 17 TR31.Binary.Leaf0109.groups TR31.Binary.Leaf0109.valid))))
    (.cut ⟨118,426,0,99,0,[18]⟩
    (.cut ⟨38,118,0,0,0,[0]⟩
    (.num 3 18 TR31.Binary.Leaf0137.groups TR31.Binary.Leaf0137.valid) (.cut ⟨38,59,0,29,0,[0]⟩
    .bc (.cut ⟨30,1,0,0,0,[0,11]⟩
    (.num 3 16 TR31.Binary.Leaf0094.groups TR31.Binary.Leaf0094.valid) (.cut ⟨21,30,8,8,0,[0]⟩
    (.num 3 15 TR31.Binary.Leaf0038.groups TR31.Binary.Leaf0038.valid) (.num 4 15 TR31.Binary.Leaf0441.groups TR31.Binary.Leaf0441.valid))))) (.cut ⟨82,228,52,50,0,[0,12]⟩
    (.cut ⟨36,53,0,2,0,[]⟩
    .bc (.cut ⟨25,49,0,12,0,[11]⟩
    (.num 3 16 TR31.Binary.Leaf0081.groups TR31.Binary.Leaf0081.valid) (.cut ⟨25,13,5,6,0,[10]⟩
    .bc (.num 4 15 TR31.Binary.Leaf0475.groups TR31.Binary.Leaf0475.valid)))) (.cut ⟨82,45,33,6,0,[0,11]⟩
    (.cut ⟨0,197,55,28,0,[]⟩
    .bc .bc) (.cut ⟨52,83,33,26,0,[0,10]⟩
    (.cut ⟨20,58,0,5,0,[]⟩
    (.num 3 15 TR31.Binary.Leaf0036.groups TR31.Binary.Leaf0036.valid) (.num 4 15 TR31.Binary.Leaf0451.groups TR31.Binary.Leaf0451.valid)) (.cut ⟨52,18,0,0,31,[0,9]⟩
    .bc (.cut ⟨32,44,0,0,0,[0]⟩
    (.num 4 14 TR31.Binary.Leaf0303.groups TR31.Binary.Leaf0303.valid) (.cut ⟨16,44,20,2,0,[0]⟩
    (.num 4 13 TR31.Binary.Leaf0233.groups TR31.Binary.Leaf0233.valid) (.num 5 13 TR31.Binary.Leaf0830.groups TR31.Binary.Leaf0830.valid)))))))) := by decide +kernel

theorem r_6_21_597 (rules : Rules) : Goal 6 21 597 :=
  fastProve rules plain (fun h => False.elim (h rfl)) test_r_6_21_597

private theorem test_r_6_28_2833 : fastRoot basic 6 28 2833 2226 607 0
    ⟨6,27,2225,607,0,0,[([8251,8253,8254,16415,16431,16439,16443,16445,16446,32799,32815,32823,32827,32829,32830,65567,65583,65591,65595,65597,65598,131103,131119,131127,131131,131133,131134,262175,262191,262199,262203,262205,262206,524319,524335,524343,524347,524349,524350,1048607,1048623,1048631,1048635,1048637,1048638,2097183,2097199,2097207,2097211,2097213,2097214,4194335,4194351,4194359,4194363,4194365,4194366,8388639,8388655,8388663,8388667,8388669,8388670,16777247,16777263,16777271,16777275,16777277,16777278,33554463,33554479,33554487,33554491,33554493,33554494,67108895,67108911,67108919,67108923,67108925,67108926],1)]⟩ ⟨22,27,606,2226,0,0,[([7864319,8126463,8257535,8323071,8355839,8372223,8380415,8384511,8386559,8387583,8388095,8388351,8388479,8388543,8388575,8388591,8388599,8388603,8388605,8388606,10485759,11534335,12058623,12320767,12451839,12517375,12550143,12566527,12574719,12578815,12580863,12581887,12582399,12582655,12582783,12582847,12582879,12582895,12582903,12582907,12582909,12582910,18874367,19922943,20447231,20709375,20840447,20905983,20938751,20955135,20963327,20967423,20969471,20970495,20971007,20971263,20971391,20971455,20971487,20971503,20971511,20971515,20971517,20971518,35651583,36700159,37224447,37486591,37617663,37683199,37715967,37732351,37740543,37744639,37746687,37747711,37748223,37748479,37748607,37748671,37748703,37748719,37748727,37748731,37748733,37748734,69206015,70254591,70778879,71041023,71172095,71237631,71270399,71286783,71294975,71299071,71301119,71302143,71302655,71302911,71303039,71303103,71303135,71303151,71303159,71303163,71303165,71303166],1)]⟩
    (.cut ⟨493,119,0,43,0,[0]⟩
    (.cut ⟨339,489,0,239,0,[12]⟩
    (.cut ⟨313,278,0,138,0,[12]⟩
    (.cut ⟨220,433,0,216,0,[12]⟩
    (.cut ⟨221,172,0,84,0,[12]⟩
    (.cut ⟨138,349,0,174,0,[12]⟩
    (.cut ⟨117,245,0,90,0,[12]⟩
    (.cut ⟨90,181,0,90,0,[12]⟩
    (.cut ⟨98,52,0,25,0,[12]⟩
    (.cut ⟨63,106,0,44,0,[12]⟩
    (.cut ⟨54,56,0,22,0,[12]⟩
    (.cut ⟨7,182,0,62,0,[12]⟩
    (.cut ⟨36,0,0,0,0,[12]⟩
    (.cut ⟨0,115,0,0,0,[12]⟩
    (.cut ⟨18,1,0,0,0,[]⟩
    (.num 6 12 TR31.Binary.Leaf0956.groups TR31.Binary.Leaf0956.valid) (.num 5 12 TR31.Binary.Leaf0547.groups TR31.Binary.Leaf0547.valid)) (.num 5 13 TR31.Binary.Leaf0816.groups TR31.Binary.Leaf0816.valid)) (.cut ⟨16,0,0,0,18,[]⟩
    (.num 5 13 TR31.Binary.Leaf0769.groups TR31.Binary.Leaf0769.valid) (.num 4 13 TR31.Binary.Leaf0191.groups TR31.Binary.Leaf0191.valid))) .bc) (.cut ⟨20,0,0,0,19,[3]⟩
    (.cut ⟨0,27,41,13,0,[8]⟩
    (.cut ⟨16,0,0,0,6,[]⟩
    (.num 5 13 TR31.Binary.Leaf0789.groups TR31.Binary.Leaf0789.valid) (.num 4 13 TR31.Binary.Leaf0189.groups TR31.Binary.Leaf0189.valid)) .bc) (.num 4 15 TR31.Binary.Leaf0400.groups TR31.Binary.Leaf0400.valid))) (.cut ⟨0,9,133,4,0,[3]⟩
    (.cut ⟨23,0,0,0,0,[]⟩
    (.cut ⟨0,69,0,0,0,[]⟩
    (.cut ⟨15,3,0,0,0,[]⟩
    (.num 5 13 TR31.Binary.Leaf0703.groups TR31.Binary.Leaf0703.valid) (.num 4 13 TR31.Binary.Leaf0199.groups TR31.Binary.Leaf0199.valid)) .bc) (.num 4 15 TR31.Binary.Leaf0379.groups TR31.Binary.Leaf0379.valid)) .bc)) (.cut ⟨32,0,0,0,2,[3]⟩
    (.cut ⟨0,29,192,14,0,[10]⟩
    (.cut ⟨25,0,0,0,1,[]⟩
    (.cut ⟨0,55,0,27,0,[8]⟩
    (.cut ⟨15,0,0,0,0,[]⟩
    (.num 5 13 TR31.Binary.Leaf0683.groups TR31.Binary.Leaf0683.valid) (.num 4 13 TR31.Binary.Leaf0207.groups TR31.Binary.Leaf0207.valid)) .bc) (.num 4 15 TR31.Binary.Leaf0358.groups TR31.Binary.Leaf0358.valid)) .bc) (.cut ⟨0,25,13,0,26,[]⟩
    (.cut ⟨4,0,0,0,0,[15]⟩
    (.num 4 15 TR31.Binary.Leaf0327.groups TR31.Binary.Leaf0327.valid) (.num 3 15 TR31.Binary.Leaf0024.groups TR31.Binary.Leaf0024.valid)) (.num 3 16 TR31.Binary.Leaf0065.groups TR31.Binary.Leaf0065.valid)))) .bc) .bc) .bc) .bc) .bc) .bc) .bc) (.cut ⟨66,16,577,8,172,[0,3]⟩
    .bc (.cut ⟨14,0,160,0,22,[0,2]⟩
    .bc (.num 3 24 TR31.Binary.Leaf0178.groups TR31.Binary.Leaf0178.valid))))
    (.cut ⟨515,1484,0,480,0,[23]⟩
    (.cut ⟨65,1257,0,234,0,[23]⟩
    (.num 3 25 TR31.Binary.Leaf0180.groups TR31.Binary.Leaf0180.valid) .bc) .bc) := by decide +kernel

theorem r_6_28_2833 (rules : Rules) : Goal 6 28 2833 :=
  fastProve rules plain (fun h => False.elim (h rfl)) test_r_6_28_2833

private theorem test_r_6_23_980 : fastRoot basic 6 23 980 701 255 12
    ⟨6,22,701,255,0,0,[([63,95,111,119,123,125,126,159,175,183,187,189,190,207,215,219,221,222,231,235,237,238,287,303,311,315,317,318,335,399,455,459,461,462,543,559,567,571,573,574,591,655,711,715,717,718,1055,1071,1079,1083,1085,1086,1103,1167,1223,1227,1229,1230,2079,2095,2103,2107,2109,2110,2127,2191,2247,2251,2253,2254,4127,4143,4151,4155,4157,4158,4175,4239,4295,4299,4301,4302,8223,8239,8247,8251,8253,8254,8271,8335,8391,8395,8397,8398,16415,16431,16439,16443,16445,16446,16463,16527,16583,16587,16589,16590,32799,32815,32823,32827,32829,32830,32847,32911,32967,32971,32973,32974,65567,65583,65591,65595,65597,65598,65615,65679,65735,65739,65741,65742,131103,131119,131127,131131,131133,131134,131151,131215,131271,131275,131277,131278,262175,262191,262199,262203,262205,262206,262223,262287,262343,262347,262349,262350,524319,524335,524343,524347,524349,524350,524367,524431,524487,524491,524493,524494,1048607,1048623,1048631,1048635,1048637,1048638,1048655,1048719,1048775,1048779,1048781,1048782,2097183,2097199,2097207,2097211,2097213,2097214,2097231,2097295,2097351,2097355,2097357,2097358],12)]⟩ ⟨17,22,255,701,0,0,[([4194097,4194098,4194100,4194104,4194129,4194145,4194160,4194193,4194209,4194224,4194241,4194242,4194244,4194248,4194256,4194272],12)]⟩
    (.cut ⟨188,49,0,17,0,[4]⟩
    (.cut ⟨118,195,0,82,0,[5]⟩
    (.cut ⟨115,95,0,44,0,[4]⟩
    (.cut ⟨86,110,0,51,0,[]⟩
    (.cut ⟨63,106,0,38,0,[]⟩
    (.cut ⟨22,188,0,83,0,[]⟩
    (.cut ⟨49,0,0,0,0,[]⟩
    (.cut ⟨0,158,0,0,0,[]⟩
    (.cut ⟨25,6,0,3,0,[]⟩
    (.cut ⟨18,2,0,0,0,[]⟩
    (.num 6 12 TR31.Binary.Leaf0959.groups TR31.Binary.Leaf0959.valid) (.num 5 12 TR31.Binary.Leaf0546.groups TR31.Binary.Leaf0546.valid)) (.num 5 13 TR31.Binary.Leaf0700.groups TR31.Binary.Leaf0700.valid)) .bc) (.cut ⟨21,0,0,0,0,[]⟩
    (.cut ⟨0,21,60,10,0,[]⟩
    (.num 5 13 TR31.Binary.Leaf0638.groups TR31.Binary.Leaf0638.valid) .bc) (.num 4 14 TR31.Binary.Leaf0256.groups TR31.Binary.Leaf0256.valid))) .bc) (.cut ⟨0,15,131,7,0,[3]⟩
    (.cut ⟨23,0,0,0,0,[]⟩
    (.cut ⟨0,69,0,0,0,[]⟩
    (.cut ⟨15,3,0,0,0,[]⟩
    (.num 5 13 TR31.Binary.Leaf0703.groups TR31.Binary.Leaf0703.valid) (.num 4 13 TR31.Binary.Leaf0199.groups TR31.Binary.Leaf0199.valid)) .bc) (.num 4 15 TR31.Binary.Leaf0379.groups TR31.Binary.Leaf0379.valid)) .bc)) (.cut ⟨0,4,194,2,0,[3]⟩
    (.cut ⟨30,0,0,0,0,[]⟩
    (.cut ⟨0,85,0,0,0,[]⟩
    (.cut ⟨20,0,0,0,0,[]⟩
    (.cut ⟨16,0,0,0,0,[]⟩
    (.num 5 13 TR31.Binary.Leaf0762.groups TR31.Binary.Leaf0762.valid) (.num 4 13 TR31.Binary.Leaf0191.groups TR31.Binary.Leaf0191.valid)) (.num 4 14 TR31.Binary.Leaf0271.groups TR31.Binary.Leaf0271.valid)) .bc) (.cut ⟨10,0,0,0,5,[]⟩
    (.num 4 15 TR31.Binary.Leaf0411.groups TR31.Binary.Leaf0411.valid) (.num 3 15 TR31.Binary.Leaf0001.groups TR31.Binary.Leaf0001.valid))) .bc)) (.cut ⟨0,19,280,9,0,[3]⟩
    (.cut ⟨35,0,0,0,0,[]⟩
    (.cut ⟨30,0,0,0,0,[]⟩
    (.cut ⟨0,86,0,22,0,[]⟩
    (.cut ⟨20,0,0,0,0,[]⟩
    (.cut ⟨0,43,0,0,0,[]⟩
    (.num 5 13 TR31.Binary.Leaf0640.groups TR31.Binary.Leaf0640.valid) .bc) (.num 4 14 TR31.Binary.Leaf0265.groups TR31.Binary.Leaf0265.valid)) .bc) (.cut ⟨10,0,0,0,5,[]⟩
    (.num 4 15 TR31.Binary.Leaf0407.groups TR31.Binary.Leaf0407.valid) (.num 3 15 TR31.Binary.Leaf0001.groups TR31.Binary.Leaf0001.valid))) (.cut ⟨0,0,80,0,0,[]⟩
    (.cut ⟨9,0,0,0,0,[]⟩
    (.num 4 15 TR31.Binary.Leaf0333.groups TR31.Binary.Leaf0333.valid) (.num 3 15 TR31.Binary.Leaf0014.groups TR31.Binary.Leaf0014.valid)) .bc)) .bc)) (.cut ⟨21,0,0,0,35,[0,3]⟩
    (.cut ⟨32,0,111,0,35,[12]⟩
    .bc (.cut ⟨0,0,105,0,0,[]⟩
    (.cut ⟨0,0,99,0,0,[]⟩
    (.cut ⟨9,0,3,0,2,[]⟩
    (.num 4 15 TR31.Binary.Leaf0377.groups TR31.Binary.Leaf0377.valid) (.num 3 15 TR31.Binary.Leaf0014.groups TR31.Binary.Leaf0014.valid)) .bc) .bc)) (.cut ⟨2,0,0,0,0,[0]⟩
    (.cut ⟨0,22,48,0,8,[]⟩
    (.cut ⟨0,23,16,0,8,[11]⟩
    (.cut ⟨0,21,4,0,2,[10]⟩
    (.num 4 15 TR31.Binary.Leaf0418.groups TR31.Binary.Leaf0418.valid) .bc) .bc) .bc) (.num 3 18 TR31.Binary.Leaf0133.groups TR31.Binary.Leaf0133.valid)))) (.cut ⟨47,0,0,0,1,[4,3]⟩
    (.cut ⟨4,19,459,9,25,[4,13]⟩
    (.cut ⟨39,0,1,0,1,[12]⟩
    (.cut ⟨0,115,12,57,0,[11]⟩
    (.cut ⟨30,0,0,0,7,[]⟩
    (.cut ⟨24,0,0,0,0,[9]⟩
    (.cut ⟨20,0,1,0,2,[]⟩
    (.cut ⟨0,53,0,0,1,[7]⟩
    (.num 5 13 TR31.Binary.Leaf0715.groups TR31.Binary.Leaf0715.valid) .bc) (.num 4 14 TR31.Binary.Leaf0261.groups TR31.Binary.Leaf0261.valid)) (.num 4 15 TR31.Binary.Leaf0372.groups TR31.Binary.Leaf0372.valid)) (.cut ⟨10,0,0,0,2,[]⟩
    (.num 4 15 TR31.Binary.Leaf0413.groups TR31.Binary.Leaf0413.valid) (.num 3 15 TR31.Binary.Leaf0001.groups TR31.Binary.Leaf0001.valid))) .bc) (.cut ⟨0,0,124,0,0,[]⟩
    (.cut ⟨11,0,0,0,0,[]⟩
    (.cut ⟨0,5,0,0,0,[]⟩
    (.num 4 15 TR31.Binary.Leaf0325.groups TR31.Binary.Leaf0325.valid) .bc) (.num 3 16 TR31.Binary.Leaf0053.groups TR31.Binary.Leaf0053.valid)) .bc)) .bc) (.cut ⟨3,0,0,0,37,[0]⟩
    (.cut ⟨0,28,0,0,33,[13]⟩
    (.cut ⟨9,1,0,0,1,[12]⟩
    (.cut ⟨0,12,61,0,1,[11]⟩
    (.cut ⟨9,0,3,0,0,[10]⟩
    (.num 4 15 TR31.Binary.Leaf0338.groups TR31.Binary.Leaf0338.valid) (.num 3 15 TR31.Binary.Leaf0018.groups TR31.Binary.Leaf0018.valid)) (.num 3 16 TR31.Binary.Leaf0067.groups TR31.Binary.Leaf0067.valid)) (.num 3 17 TR31.Binary.Leaf0103.groups TR31.Binary.Leaf0103.valid)) (.num 3 18 TR31.Binary.Leaf0134.groups TR31.Binary.Leaf0134.valid)) (.num 3 19 TR31.Binary.Leaf0149.groups TR31.Binary.Leaf0149.valid))))
    (.cut ⟨183,701,0,17,0,[4]⟩
    (.cut ⟨56,183,0,33,0,[0]⟩
    (.num 3 20 TR31.Binary.Leaf0170.groups TR31.Binary.Leaf0170.valid) (.cut ⟨56,39,1,19,0,[3,14]⟩
    (.num 3 19 TR31.Binary.Leaf0155.groups TR31.Binary.Leaf0155.valid) (.cut ⟨45,34,0,10,0,[3,13]⟩
    (.num 3 18 TR31.Binary.Leaf0136.groups TR31.Binary.Leaf0136.valid) (.cut ⟨34,33,11,4,0,[12]⟩
    (.num 3 17 TR31.Binary.Leaf0121.groups TR31.Binary.Leaf0121.valid) (.cut ⟨34,25,0,12,0,[11]⟩
    .bc (.cut ⟨26,5,0,2,0,[10]⟩
    (.num 3 15 TR31.Binary.Leaf0046.groups TR31.Binary.Leaf0046.valid) (.num 4 15 TR31.Binary.Leaf0467.groups TR31.Binary.Leaf0467.valid))))))) (.cut ⟨133,533,72,30,0,[0,14]⟩
    (.cut ⟨50,142,0,50,0,[4]⟩
    .bc (.cut ⟨41,42,0,0,0,[3,13]⟩
    (.num 3 18 TR31.Binary.Leaf0147.groups TR31.Binary.Leaf0147.valid) (.cut ⟨41,0,4,0,0,[]⟩
    .bc (.cut ⟨31,0,2,0,0,[]⟩
    (.num 3 16 TR31.Binary.Leaf0073.groups TR31.Binary.Leaf0073.valid) (.cut ⟨22,0,12,0,0,[]⟩
    (.num 3 15 TR31.Binary.Leaf0039.groups TR31.Binary.Leaf0039.valid) (.num 4 15 TR31.Binary.Leaf0431.groups TR31.Binary.Leaf0431.valid)))))) (.cut ⟨129,245,40,122,24,[3,13]⟩
    .bc (.cut ⟨96,31,41,3,0,[12]⟩
    (.cut ⟨33,109,1,54,0,[]⟩
    .bc (.cut ⟨28,0,0,0,0,[11]⟩
    (.num 3 16 TR31.Binary.Leaf0076.groups TR31.Binary.Leaf0076.valid) (.cut ⟨28,0,2,0,0,[]⟩
    .bc (.num 4 15 TR31.Binary.Leaf0477.groups TR31.Binary.Leaf0477.valid)))) (.cut ⟨96,0,0,0,37,[11]⟩
    .bc (.cut ⟨66,1,0,0,0,[]⟩
    (.cut ⟨20,68,0,3,0,[]⟩
    (.num 3 15 TR31.Binary.Leaf0036.groups TR31.Binary.Leaf0036.valid) (.num 4 15 TR31.Binary.Leaf0454.groups TR31.Binary.Leaf0454.valid)) (.cut ⟨41,0,30,0,0,[]⟩
    (.num 4 15 TR31.Binary.Leaf0502.groups TR31.Binary.Leaf0502.valid) (.cut ⟨41,0,0,0,27,[]⟩
    .bc (.cut ⟨26,0,0,0,0,[]⟩
    (.num 4 13 TR31.Binary.Leaf0245.groups TR31.Binary.Leaf0245.valid) (.num 5 13 TR31.Binary.Leaf0866.groups TR31.Binary.Leaf0866.valid)))))))))) := by decide +kernel

theorem r_6_23_980 (rules : Rules) : Goal 6 23 980 :=
  fastProve rules plain (fun h => False.elim (h rfl)) test_r_6_23_980

end TR31.Forest.High
