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
public import TR31.Binary.Leaves0180
public import TR31.Binary.Leaves0190
public import TR31.Binary.Leaves0200
public import TR31.Binary.Leaves0220
public import TR31.Binary.Leaves0230
public import TR31.Binary.Leaves0240
public import TR31.Binary.Leaves0250
public import TR31.Binary.Leaves0260
public import TR31.Binary.Leaves0270
public import TR31.Binary.Leaves0280
public import TR31.Binary.Leaves0300
public import TR31.Binary.Leaves0320
public import TR31.Binary.Leaves0330
public import TR31.Binary.Leaves0340
public import TR31.Binary.Leaves0350
public import TR31.Binary.Leaves0360
public import TR31.Binary.Leaves0370
public import TR31.Binary.Leaves0380
public import TR31.Binary.Leaves0390
public import TR31.Binary.Leaves0400
public import TR31.Binary.Leaves0410
public import TR31.Binary.Leaves0430
public import TR31.Binary.Leaves0440
public import TR31.Binary.Leaves0450
public import TR31.Binary.Leaves0460
public import TR31.Binary.Leaves0470
public import TR31.Binary.Leaves0490
public import TR31.Binary.Leaves0500
public import TR31.Binary.Leaves0510
public import TR31.Binary.Leaves0560
public import TR31.Binary.Leaves0580
public import TR31.Binary.Leaves0640
public import TR31.Binary.Leaves0650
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
public import TR31.Binary.Leaves0820
public import TR31.Binary.Leaves0900
public import TR31.Binary.Leaves0940
public import TR31.Binary.Leaves0950
public import TR31.Forest
public import TR31.ForestFast

/- Emitted by code/orbit/forest.py. -/
@[expose] public section
namespace TR31.Forest.High
set_option maxRecDepth 85000
set_option maxHeartbeats 150000000
set_option Elab.async false

private theorem test_r_6_23_981 : fastRoot basic 6 23 981 725 256 0
    ⟨6,22,724,256,0,0,[([65595,65597,65598,131103,131119,131127,131131,131133,131134,262175,262191,262199,262203,262205,262206,524319,524335,524343,524347,524349,524350,1048607,1048623,1048631,1048635,1048637,1048638,2097183,2097199,2097207,2097211,2097213,2097214],1)]⟩ ⟨17,22,255,725,0,0,[([393211,393213,393214,589823,622591,638975,647167,651263,653311,654335,654847,655103,655231,655295,655327,655343,655351,655355,655357,655358,1114111,1146879,1163263,1171455,1175551,1177599,1178623,1179135,1179391,1179519,1179583,1179615,1179631,1179639,1179643,1179645,1179646,2162687,2195455,2211839,2220031,2224127,2226175,2227199,2227711,2227967,2228095,2228159,2228191,2228207,2228215,2228219,2228221,2228222],1)]⟩
    (.cut ⟨199,51,0,19,0,[0]⟩
    (.cut ⟨142,136,0,50,0,[15]⟩
    (.cut ⟨95,203,0,101,0,[15]⟩
    (.cut ⟨95,62,0,16,0,[15]⟩
    (.cut ⟨62,111,0,48,0,[15]⟩
    (.cut ⟨0,286,0,16,0,[15]⟩
    (.cut ⟨49,0,0,0,0,[]⟩
    (.cut ⟨36,2,0,0,0,[]⟩
    (.cut ⟨26,2,0,0,0,[]⟩
    (.cut ⟨0,81,0,2,0,[]⟩
    (.num 6 12 TR31.Binary.Leaf0944.groups TR31.Binary.Leaf0944.valid) (.num 5 12 TR31.Binary.Leaf0581.groups TR31.Binary.Leaf0581.valid)) (.num 5 13 TR31.Binary.Leaf0689.groups TR31.Binary.Leaf0689.valid)) (.cut ⟨16,0,0,0,3,[]⟩
    (.num 5 13 TR31.Binary.Leaf0765.groups TR31.Binary.Leaf0765.valid) (.num 4 13 TR31.Binary.Leaf0191.groups TR31.Binary.Leaf0191.valid))) (.cut ⟨21,0,0,0,0,[]⟩
    (.cut ⟨0,15,82,0,0,[]⟩
    (.num 5 13 TR31.Binary.Leaf0652.groups TR31.Binary.Leaf0652.valid) (.num 4 13 TR31.Binary.Leaf0225.groups TR31.Binary.Leaf0225.valid)) (.num 4 14 TR31.Binary.Leaf0256.groups TR31.Binary.Leaf0256.valid))) .bc) (.cut ⟨0,7,131,3,0,[3]⟩
    (.cut ⟨23,0,0,0,0,[]⟩
    (.cut ⟨0,69,0,0,0,[]⟩
    (.cut ⟨15,3,0,0,0,[]⟩
    (.num 5 13 TR31.Binary.Leaf0712.groups TR31.Binary.Leaf0712.valid) (.num 4 13 TR31.Binary.Leaf0198.groups TR31.Binary.Leaf0198.valid)) .bc) (.num 4 15 TR31.Binary.Leaf0378.groups TR31.Binary.Leaf0378.valid)) .bc)) (.cut ⟨34,0,0,0,19,[3]⟩
    (.cut ⟨0,40,155,0,0,[10]⟩
    (.cut ⟨25,0,0,0,9,[]⟩
    (.cut ⟨0,65,0,0,0,[8]⟩
    (.cut ⟨16,0,4,0,3,[]⟩
    (.num 5 13 TR31.Binary.Leaf0768.groups TR31.Binary.Leaf0768.valid) (.num 4 13 TR31.Binary.Leaf0195.groups TR31.Binary.Leaf0195.valid)) .bc) (.num 4 15 TR31.Binary.Leaf0355.groups TR31.Binary.Leaf0355.valid)) .bc) (.cut ⟨0,9,61,0,0,[]⟩
    (.cut ⟨9,0,0,0,0,[]⟩
    (.num 4 15 TR31.Binary.Leaf0348.groups TR31.Binary.Leaf0348.valid) (.num 3 15 TR31.Binary.Leaf0013.groups TR31.Binary.Leaf0013.valid)) .bc))) (.cut ⟨0,0,172,0,0,[3]⟩
    (.cut ⟨0,102,58,16,29,[]⟩
    (.cut ⟨27,0,0,0,0,[10]⟩
    (.cut ⟨24,0,0,0,14,[]⟩
    (.cut ⟨18,0,0,0,0,[8]⟩
    (.cut ⟨0,51,7,0,4,[]⟩
    (.num 5 13 TR31.Binary.Leaf0681.groups TR31.Binary.Leaf0681.valid) .bc) (.num 4 14 TR31.Binary.Leaf0281.groups TR31.Binary.Leaf0281.valid)) (.num 4 15 TR31.Binary.Leaf0371.groups TR31.Binary.Leaf0371.valid)) (.cut ⟨0,0,84,0,0,[]⟩
    (.num 4 15 TR31.Binary.Leaf0331.groups TR31.Binary.Leaf0331.valid) .bc)) .bc) .bc)) (.cut ⟨4,18,306,9,27,[3]⟩
    (.cut ⟨41,0,6,0,1,[12]⟩
    (.cut ⟨0,113,21,56,0,[11]⟩
    (.cut ⟨30,0,0,0,11,[]⟩
    (.cut ⟨23,0,0,0,0,[9]⟩
    (.cut ⟨20,0,1,0,3,[]⟩
    (.cut ⟨0,52,2,0,1,[7]⟩
    (.num 5 13 TR31.Binary.Leaf0716.groups TR31.Binary.Leaf0716.valid) .bc) (.num 4 14 TR31.Binary.Leaf0261.groups TR31.Binary.Leaf0261.valid)) (.num 4 15 TR31.Binary.Leaf0383.groups TR31.Binary.Leaf0383.valid)) (.cut ⟨10,0,0,0,1,[]⟩
    (.num 4 15 TR31.Binary.Leaf0414.groups TR31.Binary.Leaf0414.valid) (.num 3 15 TR31.Binary.Leaf0001.groups TR31.Binary.Leaf0001.valid))) .bc) (.cut ⟨0,0,125,0,0,[]⟩
    (.cut ⟨11,0,0,0,0,[]⟩
    (.cut ⟨0,11,3,0,1,[]⟩
    (.num 4 15 TR31.Binary.Leaf0321.groups TR31.Binary.Leaf0321.valid) .bc) (.num 3 16 TR31.Binary.Leaf0054.groups TR31.Binary.Leaf0054.valid)) .bc)) .bc)) (.cut ⟨58,0,0,0,13,[0,3]⟩
    (.cut ⟨4,22,449,11,22,[14,13]⟩
    (.cut ⟨42,0,0,0,8,[14,12]⟩
    (.cut ⟨0,114,12,57,0,[14,11]⟩
    (.cut ⟨30,0,0,0,10,[14]⟩
    (.cut ⟨22,0,0,0,0,[14,9]⟩
    (.cut ⟨0,52,11,13,0,[]⟩
    (.cut ⟨15,0,0,0,0,[]⟩
    (.num 5 13 TR31.Binary.Leaf0654.groups TR31.Binary.Leaf0654.valid) (.num 4 13 TR31.Binary.Leaf0209.groups TR31.Binary.Leaf0209.valid)) .bc) (.num 4 15 TR31.Binary.Leaf0390.groups TR31.Binary.Leaf0390.valid)) (.cut ⟨10,0,0,0,0,[]⟩
    (.num 4 15 TR31.Binary.Leaf0416.groups TR31.Binary.Leaf0416.valid) (.num 3 15 TR31.Binary.Leaf0001.groups TR31.Binary.Leaf0001.valid))) .bc) (.cut ⟨0,0,117,0,0,[]⟩
    (.cut ⟨10,0,0,0,0,[]⟩
    (.cut ⟨9,0,0,0,0,[]⟩
    (.num 4 15 TR31.Binary.Leaf0373.groups TR31.Binary.Leaf0373.valid) (.num 3 15 TR31.Binary.Leaf0011.groups TR31.Binary.Leaf0011.valid)) (.num 3 16 TR31.Binary.Leaf0060.groups TR31.Binary.Leaf0060.valid)) .bc)) .bc) (.cut ⟨0,17,98,0,21,[0]⟩
    (.cut ⟨11,0,0,0,0,[13,13]⟩
    (.cut ⟨12,0,0,0,0,[13]⟩
    (.cut ⟨0,22,11,0,5,[13]⟩
    (.cut ⟨8,2,0,1,0,[13,10]⟩
    (.num 4 15 TR31.Binary.Leaf0329.groups TR31.Binary.Leaf0329.valid) (.num 3 15 TR31.Binary.Leaf0019.groups TR31.Binary.Leaf0019.valid)) .bc) (.num 3 17 TR31.Binary.Leaf0099.groups TR31.Binary.Leaf0099.valid)) (.num 3 18 TR31.Binary.Leaf0132.groups TR31.Binary.Leaf0132.valid)) (.num 3 19 TR31.Binary.Leaf0154.groups TR31.Binary.Leaf0154.valid))))
    (.cut ⟨182,725,0,1,0,[19]⟩
    (.cut ⟨56,182,0,12,0,[19]⟩
    (.num 3 20 TR31.Binary.Leaf0166.groups TR31.Binary.Leaf0166.valid) (.cut ⟨56,53,3,19,0,[14]⟩
    (.num 3 19 TR31.Binary.Leaf0156.groups TR31.Binary.Leaf0156.valid) (.cut ⟨44,27,3,0,0,[13]⟩
    (.num 3 18 TR31.Binary.Leaf0145.groups TR31.Binary.Leaf0145.valid) (.cut ⟨44,0,0,0,0,[]⟩
    .bc (.cut ⟨34,0,0,0,0,[]⟩
    (.num 3 16 TR31.Binary.Leaf0085.groups TR31.Binary.Leaf0085.valid) (.cut ⟨25,0,10,0,0,[]⟩
    (.num 3 15 TR31.Binary.Leaf0041.groups TR31.Binary.Leaf0041.valid) (.num 4 15 TR31.Binary.Leaf0437.groups TR31.Binary.Leaf0437.valid))))))) (.cut ⟨182,144,17,49,0,[14]⟩
    .bc (.cut ⟨134,47,17,16,0,[13]⟩
    (.cut ⟨48,35,0,0,0,[]⟩
    .bc (.cut ⟨36,35,0,0,0,[]⟩
    (.num 3 17 TR31.Binary.Leaf0117.groups TR31.Binary.Leaf0117.valid) (.cut ⟨36,0,0,0,0,[]⟩
    .bc (.cut ⟨27,0,0,0,0,[]⟩
    (.num 3 15 TR31.Binary.Leaf0043.groups TR31.Binary.Leaf0043.valid) (.num 4 15 TR31.Binary.Leaf0460.groups TR31.Binary.Leaf0460.valid))))) (.cut ⟨91,64,65,9,0,[12]⟩
    (.cut ⟨30,107,0,1,0,[]⟩
    (.num 3 17 TR31.Binary.Leaf0112.groups TR31.Binary.Leaf0112.valid) (.cut ⟨30,52,0,26,0,[11]⟩
    .bc (.cut ⟨23,1,0,0,0,[10]⟩
    (.num 3 15 TR31.Binary.Leaf0048.groups TR31.Binary.Leaf0048.valid) (.num 4 15 TR31.Binary.Leaf0470.groups TR31.Binary.Leaf0470.valid)))) (.cut ⟨91,31,0,0,54,[11]⟩
    .bc (.cut ⟨60,40,0,1,0,[]⟩
    (.cut ⟨21,60,0,1,0,[]⟩
    (.num 3 15 TR31.Binary.Leaf0037.groups TR31.Binary.Leaf0037.valid) (.num 4 15 TR31.Binary.Leaf0446.groups TR31.Binary.Leaf0446.valid)) (.cut ⟨35,38,31,19,0,[9]⟩
    (.num 4 15 TR31.Binary.Leaf0499.groups TR31.Binary.Leaf0499.valid) (.cut ⟨35,0,27,0,7,[8]⟩
    .bc (.cut ⟨19,19,27,0,0,[]⟩
    (.num 4 13 TR31.Binary.Leaf0236.groups TR31.Binary.Leaf0236.valid) (.num 5 13 TR31.Binary.Leaf0819.groups TR31.Binary.Leaf0819.valid)))))))))) := by decide +kernel

theorem r_6_23_981 (rules : Rules) : Goal 6 23 981 :=
  fastProve rules plain (fun h => False.elim (h rfl)) test_r_6_23_981

private theorem test_r_6_24_1234 : fastRoot basic 6 24 1234 926 308 0
    ⟨6,23,926,308,0,0,[]⟩ ⟨18,23,308,926,0,0,[]⟩
    (.cut ⟨235,100,0,37,0,[]⟩
    (.cut ⟨178,149,0,29,0,[]⟩
    (.cut ⟨137,159,0,30,0,[]⟩
    (.cut ⟨90,224,0,112,0,[]⟩
    (.cut ⟨88,99,0,31,0,[]⟩
    (.cut ⟨64,101,0,37,0,[]⟩
    (.cut ⟨55,51,0,15,0,[]⟩
    (.cut ⟨7,181,0,65,0,[]⟩
    (.cut ⟨36,0,0,0,0,[]⟩
    (.cut ⟨0,113,0,0,0,[]⟩
    (.cut ⟨16,11,0,2,0,[]⟩
    (.num 6 12 TR31.Binary.Leaf0944.groups TR31.Binary.Leaf0944.valid) (.num 5 12 TR31.Binary.Leaf0561.groups TR31.Binary.Leaf0561.valid)) .bc) (.cut ⟨16,0,0,0,18,[]⟩
    (.num 5 13 TR31.Binary.Leaf0769.groups TR31.Binary.Leaf0769.valid) (.num 4 13 TR31.Binary.Leaf0191.groups TR31.Binary.Leaf0191.valid))) .bc) (.cut ⟨22,0,0,0,9,[3]⟩
    (.cut ⟨0,29,61,14,0,[8]⟩
    (.cut ⟨16,0,1,0,4,[]⟩
    (.num 5 13 TR31.Binary.Leaf0795.groups TR31.Binary.Leaf0795.valid) (.num 4 13 TR31.Binary.Leaf0189.groups TR31.Binary.Leaf0189.valid)) .bc) (.num 4 15 TR31.Binary.Leaf0389.groups TR31.Binary.Leaf0389.valid))) (.cut ⟨0,13,134,6,0,[3]⟩
    (.cut ⟨24,0,0,0,0,[]⟩
    (.cut ⟨0,69,0,0,0,[]⟩
    (.cut ⟨15,3,0,0,0,[]⟩
    (.num 5 13 TR31.Binary.Leaf0702.groups TR31.Binary.Leaf0702.valid) (.num 4 13 TR31.Binary.Leaf0199.groups TR31.Binary.Leaf0199.valid)) .bc) (.num 4 15 TR31.Binary.Leaf0370.groups TR31.Binary.Leaf0370.valid)) .bc)) (.cut ⟨0,33,198,0,0,[3]⟩
    (.cut ⟨29,6,0,3,0,[]⟩
    (.cut ⟨25,0,0,0,0,[]⟩
    (.cut ⟨0,41,0,18,0,[]⟩
    (.cut ⟨15,1,0,0,0,[]⟩
    (.num 5 13 TR31.Binary.Leaf0779.groups TR31.Binary.Leaf0779.valid) (.num 4 13 TR31.Binary.Leaf0201.groups TR31.Binary.Leaf0201.valid)) .bc) (.num 4 15 TR31.Binary.Leaf0354.groups TR31.Binary.Leaf0354.valid)) (.cut ⟨9,0,0,0,0,[2]⟩
    (.num 4 15 TR31.Binary.Leaf0405.groups TR31.Binary.Leaf0405.valid) (.num 3 15 TR31.Binary.Leaf0004.groups TR31.Binary.Leaf0004.valid))) .bc)) (.cut ⟨0,0,143,0,0,[3]⟩
    (.cut ⟨0,112,62,56,0,[]⟩
    (.cut ⟨31,0,0,0,6,[]⟩
    (.cut ⟨25,0,0,0,9,[9]⟩
    (.cut ⟨0,28,57,14,0,[8]⟩
    (.cut ⟨16,0,1,0,0,[]⟩
    (.num 5 13 TR31.Binary.Leaf0788.groups TR31.Binary.Leaf0788.valid) (.num 4 13 TR31.Binary.Leaf0190.groups TR31.Binary.Leaf0190.valid)) .bc) (.num 4 15 TR31.Binary.Leaf0357.groups TR31.Binary.Leaf0357.valid)) (.cut ⟨10,0,0,0,0,[]⟩
    (.num 4 15 TR31.Binary.Leaf0397.groups TR31.Binary.Leaf0397.valid) (.num 3 15 TR31.Binary.Leaf0002.groups TR31.Binary.Leaf0002.valid))) .bc) .bc)) (.cut ⟨4,99,94,30,141,[3]⟩
    (.cut ⟨31,0,0,0,0,[12]⟩
    (.cut ⟨37,0,0,0,6,[]⟩
    (.cut ⟨0,83,64,41,31,[10]⟩
    (.cut ⟨21,0,4,0,2,[9]⟩
    (.cut ⟨20,0,0,0,11,[8]⟩
    (.cut ⟨0,47,6,0,3,[7]⟩
    (.num 5 13 TR31.Binary.Leaf0722.groups TR31.Binary.Leaf0722.valid) .bc) (.num 4 14 TR31.Binary.Leaf0262.groups TR31.Binary.Leaf0262.valid)) (.num 4 15 TR31.Binary.Leaf0399.groups TR31.Binary.Leaf0399.valid)) .bc) (.cut ⟨11,0,0,0,0,[]⟩
    (.cut ⟨0,5,51,0,7,[]⟩
    (.num 4 15 TR31.Binary.Leaf0340.groups TR31.Binary.Leaf0340.valid) .bc) (.num 3 16 TR31.Binary.Leaf0051.groups TR31.Binary.Leaf0051.valid))) (.cut ⟨0,0,121,0,0,[]⟩
    (.cut ⟨0,0,102,0,0,[]⟩
    (.cut ⟨10,0,0,0,1,[]⟩
    (.num 4 15 TR31.Binary.Leaf0395.groups TR31.Binary.Leaf0395.valid) (.num 3 15 TR31.Binary.Leaf0002.groups TR31.Binary.Leaf0002.valid)) .bc) .bc)) .bc)) (.cut ⟨11,91,171,45,96,[3]⟩
    (.cut ⟨45,0,0,0,1,[13]⟩
    (.cut ⟨0,67,244,14,0,[12]⟩
    (.cut ⟨36,0,1,0,0,[]⟩
    (.cut ⟨30,0,0,0,0,[]⟩
    (.cut ⟨0,84,0,0,0,[]⟩
    (.cut ⟨20,0,0,0,0,[]⟩
    (.cut ⟨16,0,0,0,0,[]⟩
    (.num 5 13 TR31.Binary.Leaf0762.groups TR31.Binary.Leaf0762.valid) (.num 4 13 TR31.Binary.Leaf0191.groups TR31.Binary.Leaf0191.valid)) (.num 4 14 TR31.Binary.Leaf0271.groups TR31.Binary.Leaf0271.valid)) .bc) (.cut ⟨10,0,0,0,5,[]⟩
    (.num 4 15 TR31.Binary.Leaf0411.groups TR31.Binary.Leaf0411.valid) (.num 3 15 TR31.Binary.Leaf0001.groups TR31.Binary.Leaf0001.valid))) (.cut ⟨11,0,0,0,11,[]⟩
    (.cut ⟨0,1,65,0,0,[10]⟩
    (.num 4 15 TR31.Binary.Leaf0350.groups TR31.Binary.Leaf0350.valid) .bc) (.num 3 16 TR31.Binary.Leaf0050.groups TR31.Binary.Leaf0050.valid))) .bc) (.cut ⟨0,0,149,0,0,[]⟩
    (.cut ⟨12,0,0,0,0,[]⟩
    (.cut ⟨0,6,69,0,0,[]⟩
    (.cut ⟨9,0,0,0,0,[]⟩
    (.num 4 15 TR31.Binary.Leaf0362.groups TR31.Binary.Leaf0362.valid) (.num 3 15 TR31.Binary.Leaf0012.groups TR31.Binary.Leaf0012.valid)) .bc) (.num 3 17 TR31.Binary.Leaf0098.groups TR31.Binary.Leaf0098.valid)) .bc)) .bc)) (.cut ⟨19,20,460,10,57,[3]⟩
    (.cut ⟨56,0,0,0,58,[14]⟩
    (.cut ⟨4,118,58,59,0,[13]⟩
    (.cut ⟨43,2,0,1,13,[]⟩
    (.cut ⟨35,0,0,0,0,[11]⟩
    (.cut ⟨30,0,0,0,0,[]⟩
    (.cut ⟨0,75,22,21,11,[]⟩
    (.cut ⟨18,0,0,0,0,[8]⟩
    (.cut ⟨0,51,6,0,3,[]⟩
    (.num 5 13 TR31.Binary.Leaf0646.groups TR31.Binary.Leaf0646.valid) (.num 4 13 TR31.Binary.Leaf0220.groups TR31.Binary.Leaf0220.valid)) (.num 4 14 TR31.Binary.Leaf0282.groups TR31.Binary.Leaf0282.valid)) .bc) (.cut ⟨10,0,0,0,5,[]⟩
    (.num 4 15 TR31.Binary.Leaf0406.groups TR31.Binary.Leaf0406.valid) (.num 3 15 TR31.Binary.Leaf0001.groups TR31.Binary.Leaf0001.valid))) (.cut ⟨0,0,91,0,0,[]⟩
    (.cut ⟨9,0,0,0,0,[]⟩
    (.num 4 15 TR31.Binary.Leaf0333.groups TR31.Binary.Leaf0333.valid) (.num 3 15 TR31.Binary.Leaf0014.groups TR31.Binary.Leaf0014.valid)) .bc)) (.cut ⟨12,0,0,0,21,[2]⟩
    (.cut ⟨0,10,47,0,12,[11]⟩
    (.cut ⟨8,1,0,0,0,[10]⟩
    (.num 4 15 TR31.Binary.Leaf0376.groups TR31.Binary.Leaf0376.valid) (.num 3 15 TR31.Binary.Leaf0020.groups TR31.Binary.Leaf0020.valid)) (.num 3 16 TR31.Binary.Leaf0069.groups TR31.Binary.Leaf0069.valid)) (.num 3 17 TR31.Binary.Leaf0097.groups TR31.Binary.Leaf0097.valid))) .bc) (.cut ⟨0,0,180,0,1,[]⟩
    (.cut ⟨14,0,0,0,0,[13]⟩
    (.cut ⟨0,7,36,0,0,[]⟩
    (.cut ⟨10,2,0,1,0,[]⟩
    (.cut ⟨9,0,0,0,0,[]⟩
    (.num 4 15 TR31.Binary.Leaf0374.groups TR31.Binary.Leaf0374.valid) (.num 3 15 TR31.Binary.Leaf0011.groups TR31.Binary.Leaf0011.valid)) (.num 3 16 TR31.Binary.Leaf0055.groups TR31.Binary.Leaf0055.valid)) .bc) (.num 3 18 TR31.Binary.Leaf0128.groups TR31.Binary.Leaf0128.valid)) .bc)) .bc))
    (.cut ⟨228,926,0,321,0,[]⟩
    (.cut ⟨80,0,0,0,0,[]⟩
    .bc (.cut ⟨63,0,0,0,0,[]⟩
    (.num 3 20 TR31.Binary.Leaf0168.groups TR31.Binary.Leaf0168.valid) (.cut ⟨63,0,0,0,0,[]⟩
    .bc (.cut ⟨50,0,0,0,0,[]⟩
    (.num 3 18 TR31.Binary.Leaf0143.groups TR31.Binary.Leaf0143.valid) (.cut ⟨39,0,11,0,0,[]⟩
    (.num 3 17 TR31.Binary.Leaf0110.groups TR31.Binary.Leaf0110.valid) (.cut ⟨31,0,15,0,0,[]⟩
    (.num 3 16 TR31.Binary.Leaf0070.groups TR31.Binary.Leaf0070.valid) (.cut ⟨25,0,14,0,0,[]⟩
    (.num 3 15 TR31.Binary.Leaf0029.groups TR31.Binary.Leaf0029.valid) (.num 4 15 TR31.Binary.Leaf0434.groups TR31.Binary.Leaf0434.valid)))))))) (.cut ⟨179,284,80,24,0,[15]⟩
    (.cut ⟨49,279,0,41,0,[]⟩
    .bc (.cut ⟨49,98,0,0,0,[14]⟩
    .bc (.cut ⟨49,0,0,0,0,[]⟩
    .bc (.cut ⟨37,0,0,0,0,[]⟩
    (.num 3 17 TR31.Binary.Leaf0118.groups TR31.Binary.Leaf0118.valid) (.cut ⟨37,0,0,0,0,[]⟩
    .bc (.num 4 16 TR31.Binary.Leaf0513.groups TR31.Binary.Leaf0513.valid)))))) (.cut ⟨179,25,64,1,0,[14]⟩
    .bc (.cut ⟨127,47,64,0,0,[13]⟩
    (.cut ⟨38,128,0,7,0,[]⟩
    (.num 3 18 TR31.Binary.Leaf0137.groups TR31.Binary.Leaf0137.valid) (.cut ⟨38,57,0,28,0,[12]⟩
    .bc (.cut ⟨30,6,0,0,0,[11]⟩
    (.num 3 16 TR31.Binary.Leaf0095.groups TR31.Binary.Leaf0095.valid) (.cut ⟨21,34,8,11,0,[]⟩
    (.num 3 15 TR31.Binary.Leaf0038.groups TR31.Binary.Leaf0038.valid) (.num 4 15 TR31.Binary.Leaf0442.groups TR31.Binary.Leaf0442.valid))))) (.cut ⟨127,24,0,12,30,[]⟩
    .bc (.cut ⟨92,0,0,0,0,[11]⟩
    (.cut ⟨35,0,0,0,0,[]⟩
    (.num 3 16 TR31.Binary.Leaf0096.groups TR31.Binary.Leaf0096.valid) (.cut ⟨26,0,0,0,0,[]⟩
    (.num 3 15 TR31.Binary.Leaf0042.groups TR31.Binary.Leaf0042.valid) (.num 4 15 TR31.Binary.Leaf0459.groups TR31.Binary.Leaf0459.valid))) (.cut ⟨62,12,35,0,0,[]⟩
    (.cut ⟨20,62,0,0,0,[]⟩
    (.num 3 15 TR31.Binary.Leaf0036.groups TR31.Binary.Leaf0036.valid) (.num 4 15 TR31.Binary.Leaf0455.groups TR31.Binary.Leaf0455.valid)) (.cut ⟨38,6,65,0,0,[]⟩
    (.num 4 15 TR31.Binary.Leaf0506.groups TR31.Binary.Leaf0506.valid) (.cut ⟨38,3,22,1,0,[]⟩
    .bc (.cut ⟨23,0,22,0,0,[7]⟩
    (.num 4 13 TR31.Binary.Leaf0244.groups TR31.Binary.Leaf0244.valid) (.num 5 13 TR31.Binary.Leaf0827.groups TR31.Binary.Leaf0827.valid))))))))))) := by decide +kernel

theorem r_6_24_1234 (rules : Rules) : Goal 6 24 1234 :=
  fastProve rules plain (fun h => False.elim (h rfl)) test_r_6_24_1234

private theorem test_r_6_28_2832 : fastRoot basic 6 28 2832 2225 607 0
    ⟨6,27,2225,607,0,0,[]⟩ ⟨22,27,607,2225,0,0,[]⟩
    (.cut ⟨493,121,0,60,0,[]⟩
    (.cut ⟨339,489,0,244,0,[]⟩
    (.cut ⟨313,278,0,135,0,[]⟩
    (.cut ⟨220,432,0,216,0,[]⟩
    (.cut ⟨221,172,0,82,0,[]⟩
    (.cut ⟨138,349,0,174,0,[]⟩
    (.cut ⟨117,245,0,95,0,[]⟩
    (.cut ⟨90,181,0,90,0,[]⟩
    (.cut ⟨98,52,0,23,0,[]⟩
    (.cut ⟨63,105,0,30,0,[]⟩
    (.cut ⟨54,56,0,21,0,[]⟩
    (.cut ⟨7,182,0,65,0,[]⟩
    (.cut ⟨36,0,0,0,0,[]⟩
    (.cut ⟨0,113,0,0,0,[]⟩
    (.cut ⟨16,11,0,2,0,[]⟩
    (.num 6 12 TR31.Binary.Leaf0944.groups TR31.Binary.Leaf0944.valid) (.num 5 12 TR31.Binary.Leaf0561.groups TR31.Binary.Leaf0561.valid)) .bc) (.cut ⟨16,0,0,0,18,[]⟩
    (.num 5 13 TR31.Binary.Leaf0769.groups TR31.Binary.Leaf0769.valid) (.num 4 13 TR31.Binary.Leaf0191.groups TR31.Binary.Leaf0191.valid))) .bc) (.cut ⟨20,0,0,0,29,[3]⟩
    (.cut ⟨0,52,10,17,5,[8]⟩
    (.cut ⟨16,0,0,0,5,[7]⟩
    (.num 5 13 TR31.Binary.Leaf0790.groups TR31.Binary.Leaf0790.valid) (.num 4 13 TR31.Binary.Leaf0194.groups TR31.Binary.Leaf0194.valid)) .bc) (.num 4 15 TR31.Binary.Leaf0401.groups TR31.Binary.Leaf0401.valid))) (.cut ⟨0,22,133,11,0,[3]⟩
    (.cut ⟨23,0,0,0,0,[]⟩
    (.cut ⟨0,69,0,0,0,[]⟩
    (.cut ⟨15,3,0,0,0,[]⟩
    (.num 5 13 TR31.Binary.Leaf0703.groups TR31.Binary.Leaf0703.valid) (.num 4 13 TR31.Binary.Leaf0199.groups TR31.Binary.Leaf0199.valid)) .bc) (.num 4 15 TR31.Binary.Leaf0379.groups TR31.Binary.Leaf0379.valid)) .bc)) (.cut ⟨32,2,0,0,0,[3]⟩
    (.cut ⟨0,29,196,14,0,[]⟩
    (.cut ⟨25,0,0,0,0,[]⟩
    (.cut ⟨0,55,0,27,0,[]⟩
    (.cut ⟨15,0,0,0,0,[]⟩
    (.num 5 13 TR31.Binary.Leaf0680.groups TR31.Binary.Leaf0680.valid) (.num 4 13 TR31.Binary.Leaf0207.groups TR31.Binary.Leaf0207.valid)) .bc) (.num 4 15 TR31.Binary.Leaf0358.groups TR31.Binary.Leaf0358.valid)) .bc) (.cut ⟨0,25,13,0,26,[]⟩
    (.cut ⟨4,0,0,0,0,[15]⟩
    (.num 4 15 TR31.Binary.Leaf0327.groups TR31.Binary.Leaf0327.valid) (.num 3 15 TR31.Binary.Leaf0024.groups TR31.Binary.Leaf0024.valid)) (.num 3 16 TR31.Binary.Leaf0065.groups TR31.Binary.Leaf0065.valid)))) .bc) .bc) .bc) .bc) .bc) .bc) .bc) .bc)
    (.cut ⟨515,1483,0,477,0,[]⟩
    (.cut ⟨65,1257,0,231,0,[]⟩
    (.num 3 25 TR31.Binary.Leaf0181.groups TR31.Binary.Leaf0181.valid) .bc) .bc) := by decide +kernel

theorem r_6_28_2832 (rules : Rules) : Goal 6 28 2832 :=
  fastProve rules plain (fun h => False.elim (h rfl)) test_r_6_28_2832

private theorem test_r_6_21_596 : fastRoot basic 6 21 596 426 170 0
    ⟨6,20,426,170,0,0,[]⟩ ⟨15,20,170,426,0,0,[]⟩
    (.cut ⟨130,33,0,10,0,[]⟩
    (.cut ⟨98,51,0,18,0,[]⟩
    (.cut ⟨63,104,0,37,0,[]⟩
    (.cut ⟨54,55,0,20,0,[]⟩
    (.cut ⟨0,226,0,90,0,[]⟩
    (.cut ⟨36,0,0,0,0,[]⟩
    (.cut ⟨26,0,0,0,0,[]⟩
    (.cut ⟨0,79,0,0,0,[]⟩
    (.num 6 12 TR31.Binary.Leaf0950.groups TR31.Binary.Leaf0950.valid) .bc) (.num 5 13 TR31.Binary.Leaf0694.groups TR31.Binary.Leaf0694.valid)) (.cut ⟨16,0,0,0,0,[]⟩
    (.num 5 13 TR31.Binary.Leaf0776.groups TR31.Binary.Leaf0776.valid) (.num 4 13 TR31.Binary.Leaf0191.groups TR31.Binary.Leaf0191.valid))) .bc) (.cut ⟨21,0,0,0,0,[3]⟩
    (.cut ⟨0,28,81,14,0,[]⟩
    (.cut ⟨16,0,0,0,0,[]⟩
    (.num 5 13 TR31.Binary.Leaf0792.groups TR31.Binary.Leaf0792.valid) (.num 4 13 TR31.Binary.Leaf0188.groups TR31.Binary.Leaf0188.valid)) .bc) (.num 4 15 TR31.Binary.Leaf0394.groups TR31.Binary.Leaf0394.valid))) (.cut ⟨0,15,135,7,0,[3]⟩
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
    (.num 4 15 TR31.Binary.Leaf0363.groups TR31.Binary.Leaf0363.valid) (.num 3 15 TR31.Binary.Leaf0012.groups TR31.Binary.Leaf0012.valid)) .bc))) (.cut ⟨43,0,0,0,0,[3]⟩
    (.cut ⟨0,28,296,0,0,[]⟩
    (.cut ⟨29,6,0,1,0,[]⟩
    (.cut ⟨0,61,0,30,0,[]⟩
    (.cut ⟨19,0,0,0,0,[]⟩
    (.cut ⟨15,2,0,1,0,[]⟩
    (.num 5 13 TR31.Binary.Leaf0713.groups TR31.Binary.Leaf0713.valid) (.num 4 13 TR31.Binary.Leaf0197.groups TR31.Binary.Leaf0197.valid)) (.num 4 14 TR31.Binary.Leaf0277.groups TR31.Binary.Leaf0277.valid)) .bc) (.cut ⟨9,2,0,1,0,[2]⟩
    (.num 4 15 TR31.Binary.Leaf0404.groups TR31.Binary.Leaf0404.valid) (.num 3 15 TR31.Binary.Leaf0003.groups TR31.Binary.Leaf0003.valid))) .bc) (.cut ⟨0,9,87,0,0,[]⟩
    (.cut ⟨10,0,0,0,0,[]⟩
    (.cut ⟨9,0,0,0,0,[]⟩
    (.num 4 15 TR31.Binary.Leaf0364.groups TR31.Binary.Leaf0364.valid) (.num 3 15 TR31.Binary.Leaf0012.groups TR31.Binary.Leaf0012.valid)) (.num 3 16 TR31.Binary.Leaf0061.groups TR31.Binary.Leaf0061.valid)) (.num 3 17 TR31.Binary.Leaf0108.groups TR31.Binary.Leaf0108.valid))))
    (.cut ⟨116,426,0,0,0,[]⟩
    (.cut ⟨40,116,0,12,0,[]⟩
    (.num 3 18 TR31.Binary.Leaf0138.groups TR31.Binary.Leaf0138.valid) (.cut ⟨40,30,0,14,0,[12]⟩
    (.num 3 17 TR31.Binary.Leaf0107.groups TR31.Binary.Leaf0107.valid) (.cut ⟨31,9,0,0,0,[11]⟩
    (.num 3 16 TR31.Binary.Leaf0092.groups TR31.Binary.Leaf0092.valid) (.cut ⟨22,23,9,8,0,[]⟩
    (.num 3 15 TR31.Binary.Leaf0039.groups TR31.Binary.Leaf0039.valid) (.num 4 15 TR31.Binary.Leaf0440.groups TR31.Binary.Leaf0440.valid))))) (.cut ⟨71,426,54,80,0,[]⟩
    (.cut ⟨33,71,0,1,0,[]⟩
    (.num 3 17 TR31.Binary.Leaf0114.groups TR31.Binary.Leaf0114.valid) (.cut ⟨33,34,0,17,0,[11]⟩
    .bc (.cut ⟨26,0,0,0,0,[10]⟩
    (.num 3 15 TR31.Binary.Leaf0047.groups TR31.Binary.Leaf0047.valid) (.num 4 15 TR31.Binary.Leaf0468.groups TR31.Binary.Leaf0468.valid)))) (.cut ⟨71,133,35,29,0,[11]⟩
    .bc (.cut ⟨71,0,0,0,17,[10]⟩
    .bc (.cut ⟨46,29,0,10,0,[]⟩
    (.num 4 15 TR31.Binary.Leaf0505.groups TR31.Binary.Leaf0505.valid) (.cut ⟨27,7,25,2,0,[8]⟩
    (.num 4 14 TR31.Binary.Leaf0309.groups TR31.Binary.Leaf0309.valid) (.cut ⟨27,6,0,3,0,[7]⟩
    .bc (.num 5 13 TR31.Binary.Leaf0900.groups TR31.Binary.Leaf0900.valid)))))))) := by decide +kernel

theorem r_6_21_596 (rules : Rules) : Goal 6 21 596 :=
  fastProve rules plain (fun h => False.elim (h rfl)) test_r_6_21_596

end TR31.Forest.High
