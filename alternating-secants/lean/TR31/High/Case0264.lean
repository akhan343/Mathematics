module
public import TR31.Binary.Leaves0000
public import TR31.Binary.Leaves0010
public import TR31.Binary.Leaves0030
public import TR31.Binary.Leaves0040
public import TR31.Binary.Leaves0050
public import TR31.Binary.Leaves0060
public import TR31.Binary.Leaves0070
public import TR31.Binary.Leaves0080
public import TR31.Binary.Leaves0090
public import TR31.Binary.Leaves0110
public import TR31.Binary.Leaves0120
public import TR31.Binary.Leaves0130
public import TR31.Binary.Leaves0150
public import TR31.Binary.Leaves0180
public import TR31.Binary.Leaves0190
public import TR31.Binary.Leaves0200
public import TR31.Binary.Leaves0230
public import TR31.Binary.Leaves0260
public import TR31.Binary.Leaves0270
public import TR31.Binary.Leaves0280
public import TR31.Binary.Leaves0300
public import TR31.Binary.Leaves0310
public import TR31.Binary.Leaves0320
public import TR31.Binary.Leaves0340
public import TR31.Binary.Leaves0350
public import TR31.Binary.Leaves0370
public import TR31.Binary.Leaves0390
public import TR31.Binary.Leaves0400
public import TR31.Binary.Leaves0420
public import TR31.Binary.Leaves0450
public import TR31.Binary.Leaves0460
public import TR31.Binary.Leaves0470
public import TR31.Binary.Leaves0480
public import TR31.Binary.Leaves0490
public import TR31.Binary.Leaves0500
public import TR31.Binary.Leaves0580
public import TR31.Binary.Leaves0640
public import TR31.Binary.Leaves0670
public import TR31.Binary.Leaves0690
public import TR31.Binary.Leaves0700
public import TR31.Binary.Leaves0710
public import TR31.Binary.Leaves0720
public import TR31.Binary.Leaves0730
public import TR31.Binary.Leaves0800
public import TR31.Binary.Leaves0820
public import TR31.Binary.Leaves0870
public import TR31.Binary.Leaves0890
public import TR31.Binary.Leaves0920
public import TR31.Binary.Leaves0940
public import TR31.Forest
public import TR31.ForestFast
public import TR31.High.Patch0000
public import TR31.High.Patch0010
public import TR31.High.Patch0020

/- Emitted by code/orbit/forest.py. -/
@[expose] public section
namespace TR31.Forest.High
set_option maxRecDepth 85000
set_option maxHeartbeats 150000000
set_option Elab.async false

private theorem test_r_6_19_343 : fastRoot basic 6 19 343 235 108 0
    ⟨6,18,235,108,0,0,[]⟩ ⟨13,18,108,235,0,0,[]⟩
    (.cut ⟨80,23,0,8,0,[]⟩
    (.cut ⟨65,2,0,1,0,[]⟩
    (.cut ⟨40,45,0,19,0,[]⟩
    (.cut ⟨0,163,0,0,0,[]⟩
    (.cut ⟨26,1,0,0,0,[]⟩
    (.cut ⟨0,80,0,0,0,[]⟩
    (.num 6 12 TR31.Binary.Leaf0925.groups TR31.Binary.Leaf0925.valid) (.num 5 12 TR31.Binary.Leaf0585.groups TR31.Binary.Leaf0585.valid)) (.num 5 13 TR31.Binary.Leaf0690.groups TR31.Binary.Leaf0690.valid)) .bc) (.cut ⟨16,0,0,0,9,[3]⟩
    (.cut ⟨0,21,32,10,0,[7]⟩
    (.num 5 13 TR31.Binary.Leaf0717.groups TR31.Binary.Leaf0717.valid) .bc) (.num 4 14 TR31.Binary.Leaf0287.groups TR31.Binary.Leaf0287.valid))) (.cut ⟨25,0,0,0,28,[3]⟩
    (.cut ⟨17,0,0,0,17,[8]⟩
    (.cut ⟨0,21,28,10,0,[7]⟩
    (.num 5 13 TR31.Binary.Leaf0730.groups TR31.Binary.Leaf0730.valid) .bc) (.num 4 14 TR31.Binary.Leaf0286.groups TR31.Binary.Leaf0286.valid)) (.num 4 15 TR31.Binary.Leaf0353.groups TR31.Binary.Leaf0353.valid))) (.cut ⟨29,0,0,0,7,[3]⟩
    (.cut ⟨0,25,141,0,0,[9]⟩
    (.cut ⟨20,0,1,0,2,[]⟩
    (.cut ⟨0,39,2,2,0,[7]⟩
    (.num 5 13 TR31.Binary.Leaf0643.groups TR31.Binary.Leaf0643.valid) .bc) (.num 4 14 TR31.Binary.Leaf0267.groups TR31.Binary.Leaf0267.valid)) .bc) (.cut ⟨0,8,49,0,1,[]⟩
    (.num 4 15 TR31.Binary.Leaf0324.groups TR31.Binary.Leaf0324.valid) .bc)))
    (.cut ⟨70,235,0,16,0,[]⟩
    (.cut ⟨27,70,0,9,0,[]⟩
    (.num 3 16 TR31.Binary.Leaf0081.groups TR31.Binary.Leaf0081.valid) (.cut ⟨27,8,2,4,0,[10]⟩
    (.num 3 15 TR31.Binary.Leaf0031.groups TR31.Binary.Leaf0031.valid) (.num 4 15 TR31.Binary.Leaf0478.groups TR31.Binary.Leaf0478.valid))) (.cut ⟨70,1,12,0,0,[10]⟩
    (.cut ⟨0,228,13,33,0,[]⟩
    .bc .bc) (.cut ⟨45,17,12,3,0,[]⟩
    (.num 4 15 TR31.Binary.Leaf0504.groups TR31.Binary.Leaf0504.valid) (.cut ⟨25,11,37,4,0,[8]⟩
    (.num 4 14 TR31.Binary.Leaf0300.groups TR31.Binary.Leaf0300.valid) (.cut ⟨25,3,9,1,7,[7]⟩
    .bc (.num 5 13 TR31.Binary.Leaf0877.groups TR31.Binary.Leaf0877.valid)))))) := by decide +kernel

theorem r_6_19_343 (rules : Rules) : Goal 6 19 343 :=
  fastProve rules plain (fun h => False.elim (h rfl)) test_r_6_19_343

private theorem test_r_6_19_344 : fastRoot basic 6 19 344 235 109 0
    ⟨6,18,234,109,0,0,[([175,183,187,189,190,287,303,311,315,317,318,543,559,567,571,573,574,1055,1071,1079,1083,1085,1086,2079,2095,2103,2107,2109,2110,4127,4143,4151,4155,4157,4158,8223,8239,8247,8251,8253,8254,16415,16431,16439,16443,16445,16446,32799,32815,32823,32827,32829,32830,65567,65583,65591,65595,65597,65598,131103,131119,131127,131131,131133,131134],1)]⟩ ⟨13,18,108,235,0,0,[([40951,40955,40957,40958,69631,71679,72703,73215,73471,73599,73663,73695,73711,73719,73723,73725,73726,135167,137215,138239,138751,139007,139135,139199,139231,139247,139255,139259,139261,139262],1)]⟩
    (.cut ⟨80,19,0,7,0,[0]⟩
    (.cut ⟨65,2,0,1,0,[6]⟩
    (.cut ⟨40,44,0,8,0,[6]⟩
    (.cut ⟨0,164,0,0,0,[6]⟩
    (.cut ⟨26,2,0,1,0,[6]⟩
    (.cut ⟨0,80,0,0,0,[6]⟩
    (.num 6 12 TR31.Binary.Leaf0926.groups TR31.Binary.Leaf0926.valid) (.num 5 12 TR31.Binary.Leaf0584.groups TR31.Binary.Leaf0584.valid)) (.num 5 13 TR31.Binary.Leaf0677.groups TR31.Binary.Leaf0677.valid)) .bc) (.cut ⟨0,28,49,14,0,[3]⟩
    (.cut ⟨15,3,0,0,0,[]⟩
    (.num 5 13 TR31.Binary.Leaf0704.groups TR31.Binary.Leaf0704.valid) (.num 4 13 TR31.Binary.Leaf0199.groups TR31.Binary.Leaf0199.valid)) .bc)) (.cut ⟨25,0,0,0,28,[3]⟩
    (.cut ⟨17,0,0,0,16,[8]⟩
    (.cut ⟨0,21,29,10,0,[7]⟩
    (.num 5 13 TR31.Binary.Leaf0729.groups TR31.Binary.Leaf0729.valid) .bc) (.num 4 14 TR31.Binary.Leaf0286.groups TR31.Binary.Leaf0286.valid)) (.num 4 15 TR31.Binary.Leaf0353.groups TR31.Binary.Leaf0353.valid))) (.cut ⟨29,0,0,0,5,[0,3]⟩
    (.cut ⟨0,22,144,9,0,[5,9]⟩
    (.cut ⟨20,0,1,0,1,[5]⟩
    (.cut ⟨0,39,2,0,0,[5,7]⟩
    (.num 5 13 TR31.Binary.Leaf0641.groups TR31.Binary.Leaf0641.valid) .bc) (.num 4 14 TR31.Binary.Leaf0267.groups TR31.Binary.Leaf0267.valid)) .bc) (.cut ⟨9,0,0,0,0,[0]⟩
    (.num 4 15 TR31.Binary.Leaf0402.groups TR31.Binary.Leaf0402.valid) (.num 3 15 TR31.Binary.Leaf0008.groups TR31.Binary.Leaf0008.valid))))
    (.cut ⟨71,235,0,47,0,[16]⟩
    (.cut ⟨26,71,0,3,0,[15]⟩
    (.num 3 16 TR31.Binary.Leaf0077.groups TR31.Binary.Leaf0077.valid) (.cut ⟨26,32,0,16,0,[0,10]⟩
    .bc (.num 4 15 TR31.Binary.Leaf0490.groups TR31.Binary.Leaf0490.valid))) (.cut ⟨44,141,38,4,0,[10]⟩
    (.cut ⟨27,7,0,1,0,[]⟩
    .bc (.num 4 15 TR31.Binary.Leaf0489.groups TR31.Binary.Leaf0489.valid)) (.cut ⟨44,90,13,38,0,[9]⟩
    .bc (.cut ⟨28,18,13,2,0,[8]⟩
    (.num 4 14 TR31.Binary.Leaf0316.groups TR31.Binary.Leaf0316.valid) (.cut ⟨28,14,0,7,12,[7]⟩
    .bc (.num 5 13 TR31.Binary.Leaf0892.groups TR31.Binary.Leaf0892.valid)))))) := by decide +kernel

theorem r_6_19_344 (rules : Rules) : Goal 6 19 344 :=
  fastProve rules plain (fun h => False.elim (h rfl)) test_r_6_19_344

private theorem test_r_6_20_456 : fastRoot basic 6 20 456 294 136 13
    ⟨6,19,294,136,0,0,[([63,95,111,119,123,125,126,159,175,183,187,189,190,207,215,219,221,222,231,235,237,238,287,303,311,315,317,318,335,399,455,459,461,462,543,559,567,571,573,574,591,655,711,715,717,718,1055,1071,1079,1083,1085,1086,1103,1167,1223,1227,1229,1230,2079,2095,2103,2107,2109,2110,2127,2191,2247,2251,2253,2254,4127,4143,4151,4155,4157,4158,4175,4239,4295,4299,4301,4302,8223,8239,8247,8251,8253,8254,8271,8335,8391,8395,8397,8398,16415,16431,16439,16443,16445,16446,16463,16527,16583,16587,16589,16590,32799,32815,32823,32827,32829,32830,32847,32911,32967,32971,32973,32974,65567,65583,65591,65595,65597,65598,65615,65679,65735,65739,65741,65742,131103,131119,131127,131131,131133,131134,131151,131215,131271,131275,131277,131278,262175,262191,262199,262203,262205,262206,262223,262287,262343,262347,262349,262350],13)]⟩ ⟨14,19,136,294,0,0,[([524081,524082,524084,524088,524113,524129,524144,524177,524193,524208,524225,524226,524228,524232,524240,524256],13)]⟩
    (.cut ⟨90,28,0,6,0,[4]⟩
    (.cut ⟨72,1,0,0,0,[5]⟩
    (.cut ⟨44,89,0,30,0,[4]⟩
    (.cut ⟨40,45,0,12,0,[]⟩
    (.cut ⟨0,167,0,66,0,[]⟩
    (.cut ⟨26,0,0,0,0,[]⟩
    (.cut ⟨0,77,0,0,0,[]⟩
    (.num 6 12 TR31.Binary.Leaf0929.groups TR31.Binary.Leaf0929.valid) .bc) (.num 5 13 TR31.Binary.Leaf0696.groups TR31.Binary.Leaf0696.valid)) .bc) (.cut ⟨18,0,0,0,0,[3]⟩
    (.cut ⟨0,25,48,12,0,[]⟩
    (.num 5 13 TR31.Binary.Leaf0738.groups TR31.Binary.Leaf0738.valid) .bc) (.num 4 14 TR31.Binary.Leaf0280.groups TR31.Binary.Leaf0280.valid))) (.cut ⟨0,21,88,0,0,[3]⟩
    (.cut ⟨20,0,0,0,0,[]⟩
    (.cut ⟨0,52,0,12,0,[]⟩
    (.num 5 13 TR31.Binary.Leaf0711.groups TR31.Binary.Leaf0711.valid) .bc) (.num 4 14 TR31.Binary.Leaf0260.groups TR31.Binary.Leaf0260.valid)) .bc)) (.cut ⟨18,0,0,0,30,[0]⟩
    (.cut ⟨22,0,0,0,33,[9]⟩
    (.cut ⟨0,27,36,13,0,[8]⟩
    (.cut ⟨16,0,0,0,0,[]⟩
    (.num 5 13 TR31.Binary.Leaf0803.groups TR31.Binary.Leaf0803.valid) (.num 4 13 TR31.Binary.Leaf0187.groups TR31.Binary.Leaf0187.valid)) .bc) (.num 4 15 TR31.Binary.Leaf0391.groups TR31.Binary.Leaf0391.valid)) (.cut ⟨10,0,0,0,0,[15]⟩
    (.num 4 15 TR31.Binary.Leaf0425.groups TR31.Binary.Leaf0425.valid) (.num 3 15 TR31.Binary.Leaf0002.groups TR31.Binary.Leaf0002.valid)))) (.cut ⟨23,0,0,0,37,[4,3]⟩
    (.cut ⟨0,37,130,12,0,[4,10]⟩
    (.cut ⟨25,0,0,0,9,[]⟩
    (.cut ⟨19,0,0,0,9,[8]⟩
    (.cut ⟨0,47,5,0,2,[7]⟩
    (.num 5 13 TR31.Binary.Leaf0732.groups TR31.Binary.Leaf0732.valid) .bc) (.num 4 14 TR31.Binary.Leaf0273.groups TR31.Binary.Leaf0273.valid)) (.num 4 15 TR31.Binary.Leaf0359.groups TR31.Binary.Leaf0359.valid)) .bc) (.cut ⟨11,0,0,0,1,[16]⟩
    (.cut ⟨0,3,65,0,0,[15,15]⟩
    (.num 4 15 TR31.Binary.Leaf0349.groups TR31.Binary.Leaf0349.valid) .bc) (.num 3 16 TR31.Binary.Leaf0050.groups TR31.Binary.Leaf0050.valid))))
    (.cut ⟨92,294,0,1,0,[4]⟩
    (.cut ⟨33,92,0,23,0,[0]⟩
    (.num 3 17 TR31.Binary.Leaf0122.groups TR31.Binary.Leaf0122.valid) (.cut ⟨33,4,0,1,0,[3,11]⟩
    (.num 3 16 TR31.Binary.Leaf0068.groups TR31.Binary.Leaf0068.valid) (.cut ⟨24,25,0,0,0,[3,10]⟩
    (.num 3 15 TR31.Binary.Leaf0041.groups TR31.Binary.Leaf0041.valid) (.num 4 15 TR31.Binary.Leaf0464.groups TR31.Binary.Leaf0464.valid)))) (.cut ⟨55,292,44,17,0,[0,11]⟩
    (.cut ⟨27,56,0,0,0,[4]⟩
    (.num 3 16 TR31.Binary.Leaf0090.groups TR31.Binary.Leaf0090.valid) (.cut ⟨27,0,5,0,0,[3]⟩
    .bc (.num 4 15 TR31.Binary.Leaf0472.groups TR31.Binary.Leaf0472.valid))) (.cut ⟨55,129,23,7,0,[3,10]⟩
    .bc (.cut ⟨55,0,0,0,11,[9]⟩
    .bc (.cut ⟨35,6,0,1,0,[]⟩
    (.num 4 14 TR31.Binary.Leaf0306.groups TR31.Binary.Leaf0306.valid) (.cut ⟨19,4,20,2,0,[7]⟩
    (.num 4 13 TR31.Binary.Leaf0237.groups TR31.Binary.Leaf0237.valid) (.num 5 13 TR31.Binary.Leaf0828.groups TR31.Binary.Leaf0828.valid))))))) := by decide +kernel

theorem r_6_20_456 (rules : Rules) : Goal 6 20 456 :=
  fastProve rules plain (fun h => False.elim (h rfl)) test_r_6_20_456

private theorem test_r_6_25_1540 : fastRoot basic 6 25 1540 1100 368 36
    ⟨6,24,1100,368,0,0,[([63,95,111,119,123,125,126,159,175,183,187,189,190,207,215,219,221,222,231,235,237,238,287,303,311,315,317,318,335,399,455,459,461,462,543,559,567,571,573,574,591,655,711,715,717,718,1055,1071,1079,1083,1085,1086,1103,1167,1223,1227,1229,1230,2079,2095,2103,2107,2109,2110,2127,2191,2247,2251,2253,2254,4127,4143,4151,4155,4157,4158,4175,4239,4295,4299,4301,4302,8223,8239,8247,8251,8253,8254,8271,8335,8391,8395,8397,8398,16415,16431,16439,16443,16445,16446,16463,16527,16583,16587,16589,16590,32799,32815,32823,32827,32829,32830,32847,32911,32967,32971,32973,32974,65567,65583,65591,65595,65597,65598,65615,65679,65735,65739,65741,65742,131103,131119,131127,131131,131133,131134,131151,131215,131271,131275,131277,131278,262175,262191,262199,262203,262205,262206,262223,262287,262343,262347,262349,262350,524319,524335,524343,524347,524349,524350,524367,524431,524487,524491,524493,524494,1048607,1048623,1048631,1048635,1048637,1048638,1048655,1048719,1048775,1048779,1048781,1048782,2097183,2097199,2097207,2097211,2097213,2097214,2097231,2097295,2097351,2097355,2097357,2097358,4194335,4194351,4194359,4194363,4194365,4194366,4194383,4194447,4194503,4194507,4194509,4194510,8388639,8388655,8388663,8388667,8388669,8388670,8388687,8388751,8388807,8388811,8388813,8388814],36)]⟩ ⟨19,24,368,1100,0,0,[([16777009,16777010,16777012,16777016,16777041,16777057,16777072,16777105,16777121,16777136,16777153,16777154,16777156,16777160,16777168,16777184],36)]⟩
    (.cut ⟨259,71,0,32,0,[4]⟩
    (.cut ⟨182,185,0,92,0,[5]⟩
    (.cut ⟨172,150,0,70,0,[4]⟩
    (.cut ⟨128,205,0,64,0,[]⟩
    (.cut ⟨81,266,0,133,0,[]⟩
    (.cut ⟨56,232,0,109,0,[]⟩
    (.cut ⟨85,0,0,0,0,[]⟩
    (.cut ⟨55,51,0,23,0,[]⟩
    (.cut ⟨0,225,0,112,0,[]⟩
    (.cut ⟨36,0,0,0,0,[]⟩
    (.cut ⟨26,0,0,0,0,[]⟩
    (.cut ⟨0,75,0,16,0,[]⟩
    (.num 6 12 TR31.Binary.Leaf0943.groups TR31.Binary.Leaf0943.valid) .bc) (.num 5 13 TR31.Binary.Patch0000.groups TR31.Binary.Patch0000.valid)) (.cut ⟨16,0,0,0,0,[]⟩
    (.num 5 13 TR31.Binary.Patch0001.groups TR31.Binary.Patch0001.valid) (.num 4 13 TR31.Binary.Leaf0191.groups TR31.Binary.Leaf0191.valid))) .bc) (.cut ⟨20,0,0,0,9,[3]⟩
    (.cut ⟨0,24,64,12,0,[8]⟩
    (.cut ⟨16,0,0,0,4,[]⟩
    (.num 5 13 TR31.Binary.Patch0002.groups TR31.Binary.Patch0002.valid) (.num 4 13 TR31.Binary.Leaf0190.groups TR31.Binary.Leaf0190.valid)) .bc) (.num 4 15 TR31.Binary.Patch0003.groups TR31.Binary.Patch0003.valid))) (.cut ⟨31,0,0,0,31,[]⟩
    (.cut ⟨22,0,0,0,29,[9]⟩
    (.cut ⟨0,26,48,13,0,[8]⟩
    (.cut ⟨16,0,0,0,14,[]⟩
    (.num 5 13 TR31.Binary.Patch0004.groups TR31.Binary.Patch0004.valid) (.num 4 13 TR31.Binary.Leaf0187.groups TR31.Binary.Leaf0187.valid)) .bc) (.num 4 15 TR31.Binary.Patch0005.groups TR31.Binary.Patch0005.valid)) (.cut ⟨10,0,0,0,0,[]⟩
    (.num 4 15 TR31.Binary.Patch0006.groups TR31.Binary.Patch0006.valid) (.num 3 15 TR31.Binary.Leaf0002.groups TR31.Binary.Leaf0002.valid)))) .bc) .bc) .bc) .bc) (.cut ⟨11,0,6,0,200,[0,3]⟩
    .bc (.cut ⟨0,28,88,0,32,[20]⟩
    (.cut ⟨0,24,12,0,3,[19,19]⟩
    (.cut ⟨0,20,3,0,2,[18,18,18]⟩
    (.cut ⟨11,0,0,0,0,[17,17,17]⟩
    (.cut ⟨0,27,0,0,0,[16,16]⟩
    (.num 4 16 TR31.Binary.Patch0007.groups TR31.Binary.Patch0007.valid) (.num 3 16 TR31.Binary.Patch0008.groups TR31.Binary.Patch0008.valid)) (.num 3 17 TR31.Binary.Patch0009.groups TR31.Binary.Patch0009.valid)) .bc) .bc) .bc))) (.cut ⟨35,3,0,0,343,[4,3]⟩
    (.cut ⟨19,36,155,1,0,[4,15]⟩
    (.cut ⟨62,0,0,0,0,[]⟩
    (.cut ⟨4,74,308,28,17,[]⟩
    (.cut ⟨42,0,0,0,0,[12]⟩
    (.cut ⟨0,124,9,62,0,[]⟩
    (.cut ⟨30,0,3,0,0,[]⟩
    (.cut ⟨25,0,0,0,0,[]⟩
    (.cut ⟨0,55,3,27,0,[]⟩
    (.cut ⟨15,0,1,0,1,[]⟩
    (.num 5 13 TR31.Binary.Patch0010.groups TR31.Binary.Patch0010.valid) (.num 4 13 TR31.Binary.Leaf0209.groups TR31.Binary.Leaf0209.valid)) .bc) (.num 4 15 TR31.Binary.Leaf0359.groups TR31.Binary.Leaf0359.valid)) (.cut ⟨10,0,0,0,5,[]⟩
    (.num 4 15 TR31.Binary.Patch0011.groups TR31.Binary.Patch0011.valid) (.num 3 15 TR31.Binary.Leaf0001.groups TR31.Binary.Leaf0001.valid))) .bc) (.cut ⟨0,0,114,0,0,[]⟩
    (.cut ⟨10,0,0,0,0,[]⟩
    (.cut ⟨9,0,0,0,0,[]⟩
    (.num 4 15 TR31.Binary.Leaf0373.groups TR31.Binary.Leaf0373.valid) (.num 3 15 TR31.Binary.Leaf0011.groups TR31.Binary.Leaf0011.valid)) (.num 3 16 TR31.Binary.Leaf0060.groups TR31.Binary.Leaf0060.valid)) .bc)) .bc) (.cut ⟨16,0,0,0,1,[]⟩
    (.cut ⟨0,0,141,0,0,[13]⟩
    (.cut ⟨12,0,0,0,0,[]⟩
    (.cut ⟨0,27,0,0,0,[]⟩
    (.cut ⟨9,0,0,0,0,[]⟩
    (.num 4 15 TR31.Binary.Patch0012.groups TR31.Binary.Patch0012.valid) (.num 3 15 TR31.Binary.Leaf0013.groups TR31.Binary.Leaf0013.valid)) .bc) (.num 3 17 TR31.Binary.Patch0013.groups TR31.Binary.Patch0013.valid)) .bc) (.num 3 19 TR31.Binary.Patch0014.groups TR31.Binary.Patch0014.valid))) .bc) (.cut ⟨0,17,112,0,56,[21]⟩
    (.cut ⟨0,18,0,0,0,[20,20]⟩
    (.cut ⟨12,0,0,0,0,[19,19]⟩
    (.cut ⟨13,0,0,0,0,[18]⟩
    (.cut ⟨10,5,0,2,0,[17]⟩
    (.cut ⟨0,26,0,0,0,[16]⟩
    (.num 4 16 TR31.Binary.Patch0015.groups TR31.Binary.Patch0015.valid) .bc) (.num 3 17 TR31.Binary.Patch0016.groups TR31.Binary.Patch0016.valid)) (.num 3 18 TR31.Binary.Patch0017.groups TR31.Binary.Patch0017.valid)) (.num 3 19 TR31.Binary.Patch0018.groups TR31.Binary.Patch0018.valid)) .bc) .bc)))
    (.cut ⟨286,990,0,309,0,[4]⟩
    (.cut ⟨82,198,0,0,0,[0]⟩
    .bc (.cut ⟨82,0,0,0,0,[3]⟩
    .bc (.cut ⟨66,0,0,0,0,[3]⟩
    (.num 3 20 TR31.Binary.Patch0019.groups TR31.Binary.Patch0019.valid) (.cut ⟨51,0,16,0,0,[]⟩
    (.num 3 19 TR31.Binary.Leaf0158.groups TR31.Binary.Leaf0158.valid) (.cut ⟨51,0,0,0,0,[]⟩
    .bc (.cut ⟨39,0,0,0,0,[]⟩
    (.num 3 17 TR31.Binary.Leaf0119.groups TR31.Binary.Leaf0119.valid) (.cut ⟨29,0,12,0,0,[]⟩
    (.num 3 16 TR31.Binary.Leaf0083.groups TR31.Binary.Leaf0083.valid) (.cut ⟨29,0,0,0,0,[]⟩
    .bc (.num 4 15 TR31.Binary.Leaf0482.groups TR31.Binary.Leaf0482.valid))))))))) (.cut ⟨227,372,82,30,0,[0,16]⟩
    (.cut ⟨59,315,0,46,0,[4]⟩
    .bc (.cut ⟨59,111,0,0,0,[3,15]⟩
    .bc (.cut ⟨59,0,0,0,0,[]⟩
    .bc (.cut ⟨47,0,0,0,0,[]⟩
    (.num 3 18 TR31.Binary.Patch0020.groups TR31.Binary.Patch0020.valid) (.cut ⟨35,0,12,0,0,[]⟩
    (.num 3 17 TR31.Binary.Leaf0116.groups TR31.Binary.Leaf0116.valid) (.cut ⟨35,0,0,0,0,[]⟩
    .bc (.cut ⟨26,0,0,0,0,[]⟩
    (.num 3 15 TR31.Binary.Leaf0042.groups TR31.Binary.Leaf0042.valid) (.num 4 15 TR31.Binary.Leaf0459.groups TR31.Binary.Leaf0459.valid)))))))) (.cut ⟨208,310,47,55,47,[3,15]⟩
    .bc (.cut ⟨151,230,66,44,0,[14]⟩
    (.cut ⟨57,26,0,0,0,[]⟩
    .bc (.cut ⟨43,26,0,0,0,[]⟩
    (.num 3 18 TR31.Binary.Leaf0139.groups TR31.Binary.Leaf0139.valid) (.cut ⟨43,13,0,6,0,[]⟩
    .bc (.cut ⟨33,0,0,0,0,[11]⟩
    (.num 3 16 TR31.Binary.Leaf0090.groups TR31.Binary.Leaf0090.valid) (.cut ⟨24,3,10,0,0,[]⟩
    (.num 3 15 TR31.Binary.Leaf0043.groups TR31.Binary.Leaf0043.valid) (.num 4 15 TR31.Binary.Patch0021.groups TR31.Binary.Patch0021.valid)))))) (.cut ⟨147,0,41,0,41,[13]⟩
    .bc (.cut ⟨104,44,45,0,0,[]⟩
    (.cut ⟨30,104,0,1,0,[]⟩
    (.num 3 17 TR31.Binary.Leaf0112.groups TR31.Binary.Leaf0112.valid) (.cut ⟨30,47,6,23,0,[11]⟩
    .bc (.cut ⟨23,2,6,0,0,[10]⟩
    (.num 3 15 TR31.Binary.Patch0022.groups TR31.Binary.Patch0022.valid) (.num 4 15 TR31.Binary.Patch0023.groups TR31.Binary.Patch0023.valid)))) (.cut ⟨68,44,88,0,0,[]⟩
    (.cut ⟨25,68,0,20,0,[]⟩
    (.num 3 16 TR31.Binary.Leaf0079.groups TR31.Binary.Leaf0079.valid) (.cut ⟨25,14,5,7,0,[10]⟩
    .bc (.num 4 15 TR31.Binary.Patch0024.groups TR31.Binary.Patch0024.valid))) (.cut ⟨68,22,23,11,0,[]⟩
    .bc (.cut ⟨45,0,21,0,0,[9]⟩
    (.num 4 15 TR31.Binary.Patch0025.groups TR31.Binary.Patch0025.valid) (.cut ⟨25,11,44,5,0,[]⟩
    (.num 4 14 TR31.Binary.Patch0026.groups TR31.Binary.Patch0026.valid) (.cut ⟨25,0,14,0,0,[7]⟩
    .bc (.num 5 13 TR31.Binary.Patch0027.groups TR31.Binary.Patch0027.valid)))))))))))) := by decide +kernel

theorem r_6_25_1540 (rules : Rules) : Goal 6 25 1540 :=
  fastProve rules plain (fun h => False.elim (h rfl)) test_r_6_25_1540

end TR31.Forest.High
