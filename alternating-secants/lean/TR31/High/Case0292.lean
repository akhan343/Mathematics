module
public import TR31.Binary.Leaves0030
public import TR31.Binary.Leaves0040
public import TR31.Binary.Leaves0050
public import TR31.Binary.Leaves0060
public import TR31.Binary.Leaves0080
public import TR31.Binary.Leaves0110
public import TR31.Binary.Leaves0190
public import TR31.Binary.Leaves0200
public import TR31.Binary.Leaves0210
public import TR31.Binary.Leaves0220
public import TR31.Binary.Leaves0230
public import TR31.Binary.Leaves0240
public import TR31.Binary.Leaves0250
public import TR31.Binary.Leaves0260
public import TR31.Binary.Leaves0270
public import TR31.Binary.Leaves0290
public import TR31.Binary.Leaves0300
public import TR31.Binary.Leaves0310
public import TR31.Binary.Leaves0330
public import TR31.Binary.Leaves0340
public import TR31.Binary.Leaves0360
public import TR31.Binary.Leaves0380
public import TR31.Binary.Leaves0440
public import TR31.Binary.Leaves0450
public import TR31.Binary.Leaves0460
public import TR31.Binary.Leaves0470
public import TR31.Binary.Leaves0490
public import TR31.Binary.Leaves0500
public import TR31.Binary.Leaves0520
public import TR31.Binary.Leaves0530
public import TR31.Binary.Leaves0550
public import TR31.Binary.Leaves0560
public import TR31.Binary.Leaves0570
public import TR31.Binary.Leaves0590
public import TR31.Binary.Leaves0600
public import TR31.Binary.Leaves0610
public import TR31.Binary.Leaves0620
public import TR31.Binary.Leaves0630
public import TR31.Binary.Leaves0640
public import TR31.Binary.Leaves0650
public import TR31.Binary.Leaves0660
public import TR31.Binary.Leaves0690
public import TR31.Binary.Leaves0700
public import TR31.Binary.Leaves0720
public import TR31.Binary.Leaves0730
public import TR31.Binary.Leaves0740
public import TR31.Binary.Leaves0750
public import TR31.Binary.Leaves0760
public import TR31.Binary.Leaves0770
public import TR31.Binary.Leaves0790
public import TR31.Binary.Leaves0810
public import TR31.Binary.Leaves0830
public import TR31.Binary.Leaves0840
public import TR31.Binary.Leaves0860
public import TR31.Binary.Leaves0870
public import TR31.Binary.Leaves0880
public import TR31.Binary.Leaves0890
public import TR31.Binary.Leaves0910
public import TR31.Binary.Leaves0920
public import TR31.Binary.Leaves0930
public import TR31.Binary.Leaves0940
public import TR31.Binary.Leaves0970
public import TR31.Binary.Leaves0990
public import TR31.Binary.Leaves1000
public import TR31.Binary.Leaves1010
public import TR31.Binary.Leaves1020
public import TR31.Binary.Leaves1030
public import TR31.Forest
public import TR31.ForestFast

/- Emitted by code/orbit/forest.py. -/
@[expose] public section
namespace TR31.Forest.High
set_option maxRecDepth 85000
set_option maxHeartbeats 150000000
set_option Elab.async false

private theorem test_r_7_22_1608 : fastRoot basic 7 22 1608 1097 511 0
    ⟨7,21,1097,511,0,0,[]⟩ ⟨15,21,511,1097,0,0,[]⟩
    (.cut ⟨374,103,0,51,0,[]⟩
    (.cut ⟨251,257,0,124,0,[]⟩
    (.cut ⟨151,388,0,194,0,[]⟩
    (.cut ⟨111,267,0,131,0,[]⟩
    (.cut ⟨64,255,0,127,0,[]⟩
    (.cut ⟨77,0,0,0,0,[]⟩
    (.cut ⟨42,54,0,26,0,[]⟩
    (.cut ⟨0,186,0,45,0,[]⟩
    (.cut ⟨6,71,0,0,0,[]⟩
    (.num 5 12 TR31.Binary.Leaf0604.groups TR31.Binary.Leaf0604.valid) (.num 6 12 TR31.Binary.Leaf1029.groups TR31.Binary.Leaf1029.valid)) .bc) (.cut ⟨22,0,0,0,13,[4]⟩
    (.cut ⟨0,50,0,25,0,[5]⟩
    (.num 6 12 TR31.Binary.Leaf0947.groups TR31.Binary.Leaf0947.valid) .bc) (.num 5 13 TR31.Binary.Leaf0741.groups TR31.Binary.Leaf0741.valid))) (.cut ⟨38,0,0,0,20,[]⟩
    (.cut ⟨25,0,0,0,14,[6]⟩
    (.cut ⟨14,0,10,0,5,[5]⟩
    .bc (.num 5 12 TR31.Binary.Leaf0570.groups TR31.Binary.Leaf0570.valid)) (.num 5 13 TR31.Binary.Leaf0709.groups TR31.Binary.Leaf0709.valid)) (.cut ⟨16,0,0,0,5,[]⟩
    (.num 5 13 TR31.Binary.Leaf0745.groups TR31.Binary.Leaf0745.valid) (.num 4 13 TR31.Binary.Leaf0193.groups TR31.Binary.Leaf0193.valid)))) .bc) .bc) .bc) .bc) (.cut ⟨108,0,216,0,177,[4]⟩
    .bc (.cut ⟨0,0,482,0,0,[]⟩
    (.cut ⟨37,0,0,0,0,[]⟩
    (.cut ⟨0,88,0,44,0,[]⟩
    (.cut ⟨25,0,0,0,0,[]⟩
    (.cut ⟨19,5,0,0,0,[]⟩
    (.cut ⟨0,19,0,0,0,[]⟩
    (.num 5 13 TR31.Binary.Leaf0663.groups TR31.Binary.Leaf0663.valid) .bc) (.num 4 14 TR31.Binary.Leaf0272.groups TR31.Binary.Leaf0272.valid)) (.num 4 15 TR31.Binary.Leaf0361.groups TR31.Binary.Leaf0361.valid)) .bc) (.cut ⟨11,0,0,0,0,[]⟩
    (.cut ⟨0,1,71,0,0,[]⟩
    (.num 4 15 TR31.Binary.Leaf0334.groups TR31.Binary.Leaf0334.valid) .bc) (.num 3 16 TR31.Binary.Leaf0051.groups TR31.Binary.Leaf0051.valid))) .bc)))
    (.cut ⟨369,725,0,266,0,[]⟩
    (.cut ⟨142,121,0,0,0,[]⟩
    .bc (.cut ⟨97,121,0,10,0,[]⟩
    (.cut ⟨33,97,0,30,0,[]⟩
    (.num 3 17 TR31.Binary.Leaf0114.groups TR31.Binary.Leaf0114.valid) (.cut ⟨33,4,0,2,0,[11]⟩
    (.num 3 16 TR31.Binary.Leaf0066.groups TR31.Binary.Leaf0066.valid) (.cut ⟨24,30,0,10,0,[10]⟩
    (.num 3 15 TR31.Binary.Leaf0042.groups TR31.Binary.Leaf0042.valid) (.num 4 15 TR31.Binary.Leaf0463.groups TR31.Binary.Leaf0463.valid)))) (.cut ⟨97,0,0,0,22,[11]⟩
    .bc (.cut ⟨67,7,0,0,0,[]⟩
    (.cut ⟨20,70,0,5,0,[]⟩
    (.num 3 15 TR31.Binary.Leaf0036.groups TR31.Binary.Leaf0036.valid) (.num 4 15 TR31.Binary.Leaf0453.groups TR31.Binary.Leaf0453.valid)) (.cut ⟨42,7,30,0,0,[]⟩
    (.num 4 15 TR31.Binary.Leaf0502.groups TR31.Binary.Leaf0502.valid) (.cut ⟨42,3,0,0,27,[]⟩
    .bc (.cut ⟨27,1,0,0,0,[]⟩
    (.num 4 13 TR31.Binary.Leaf0247.groups TR31.Binary.Leaf0247.valid) (.num 5 13 TR31.Binary.Leaf0868.groups TR31.Binary.Leaf0868.valid)))))))) (.cut ⟨266,96,113,7,14,[12]⟩
    (.cut ⟨103,189,0,0,0,[3]⟩
    .bc (.cut ⟨65,189,14,27,0,[]⟩
    (.cut ⟨27,65,0,3,0,[]⟩
    (.num 3 16 TR31.Binary.Leaf0081.groups TR31.Binary.Leaf0081.valid) (.cut ⟨27,4,5,2,0,[10]⟩
    .bc (.num 4 15 TR31.Binary.Leaf0474.groups TR31.Binary.Leaf0474.valid))) (.cut ⟨65,67,0,0,26,[10]⟩
    .bc (.cut ⟨39,94,0,0,0,[]⟩
    (.num 4 15 TR31.Binary.Leaf0495.groups TR31.Binary.Leaf0495.valid) (.cut ⟨39,0,11,0,4,[]⟩
    .bc (.cut ⟨24,0,11,0,0,[]⟩
    (.num 4 13 TR31.Binary.Leaf0243.groups TR31.Binary.Leaf0243.valid) (.num 5 13 TR31.Binary.Leaf0839.groups TR31.Binary.Leaf0839.valid))))))) .bc)) := by decide +kernel

theorem r_7_22_1608 (rules : Rules) : Goal 7 22 1608 :=
  fastProve rules plain (fun h => False.elim (h rfl)) test_r_7_22_1608

private theorem test_r_8_18_541 : fastRoot basic 8 18 541 301 240 0
    ⟨8,17,300,240,0,0,[([33021,33022,65663,65727,65759,65775,65783,65787,65789,65790],1)]⟩ ⟨10,17,240,301,0,0,[]⟩
    (.cut ⟨157,0,0,0,0,[0]⟩
    (.cut ⟨68,198,0,23,0,[14]⟩
    (.cut ⟨26,213,0,42,0,[]⟩
    (.cut ⟨21,80,0,13,0,[]⟩
    (.num 5 13 TR31.Binary.Leaf0898.groups TR31.Binary.Leaf0898.valid) (.cut ⟨21,0,0,0,0,[5]⟩
    .bc (.num 6 12 TR31.Binary.Leaf0933.groups TR31.Binary.Leaf0933.valid))) (.cut ⟨26,18,0,9,16,[5]⟩
    .bc (.cut ⟨17,0,0,0,0,[4]⟩
    (.num 6 12 TR31.Binary.Leaf1002.groups TR31.Binary.Leaf1002.valid) (.num 5 12 TR31.Binary.Leaf0555.groups TR31.Binary.Leaf0555.valid)))) (.cut ⟨45,0,37,0,19,[5]⟩
    (.cut ⟨23,36,0,0,0,[5]⟩
    .bc (.cut ⟨0,36,11,10,4,[]⟩
    (.num 6 12 TR31.Binary.Leaf0927.groups TR31.Binary.Leaf0927.valid) .bc)) (.cut ⟨28,0,0,0,14,[]⟩
    (.cut ⟨17,0,0,0,16,[5]⟩
    .bc (.num 5 12 TR31.Binary.Leaf0556.groups TR31.Binary.Leaf0556.valid)) (.num 5 13 TR31.Binary.Leaf0659.groups TR31.Binary.Leaf0659.valid)))) (.cut ⟨81,0,0,0,12,[0]⟩
    (.cut ⟨53,3,0,1,56,[13,6]⟩
    (.cut ⟨23,0,9,0,5,[5]⟩
    .bc (.cut ⟨0,0,65,0,0,[]⟩
    (.num 6 12 TR31.Binary.Leaf0923.groups TR31.Binary.Leaf0923.valid) .bc)) (.cut ⟨27,0,0,0,14,[4]⟩
    (.cut ⟨17,0,2,0,1,[5]⟩
    (.num 6 12 TR31.Binary.Leaf1003.groups TR31.Binary.Leaf1003.valid) (.num 5 12 TR31.Binary.Leaf0558.groups TR31.Binary.Leaf0558.valid)) (.num 5 13 TR31.Binary.Leaf0668.groups TR31.Binary.Leaf0668.valid))) (.cut ⟨37,0,0,0,26,[0]⟩
    (.cut ⟨23,2,0,1,6,[6]⟩
    (.cut ⟨0,49,38,0,0,[5]⟩
    (.num 6 12 TR31.Binary.Leaf0936.groups TR31.Binary.Leaf0936.valid) (.num 5 12 TR31.Binary.Leaf0591.groups TR31.Binary.Leaf0591.valid)) (.num 5 13 TR31.Binary.Leaf0726.groups TR31.Binary.Leaf0726.valid)) (.cut ⟨16,0,0,0,2,[0]⟩
    (.num 5 13 TR31.Binary.Leaf0760.groups TR31.Binary.Leaf0760.valid) (.num 4 13 TR31.Binary.Leaf0196.groups TR31.Binary.Leaf0196.valid)))))
    (.cut ⟨124,301,0,64,0,[]⟩
    (.cut ⟨65,124,0,12,0,[]⟩
    (.cut ⟨31,65,0,22,0,[]⟩
    (.num 4 14 TR31.Binary.Leaf0302.groups TR31.Binary.Leaf0302.valid) (.cut ⟨18,21,20,10,0,[7]⟩
    (.num 4 13 TR31.Binary.Leaf0249.groups TR31.Binary.Leaf0249.valid) (.num 5 13 TR31.Binary.Leaf0834.groups TR31.Binary.Leaf0834.valid))) (.cut ⟨28,100,51,9,0,[7]⟩
    (.cut ⟨21,40,0,0,0,[]⟩
    (.num 4 13 TR31.Binary.Leaf0238.groups TR31.Binary.Leaf0238.valid) (.num 5 13 TR31.Binary.Leaf0863.groups TR31.Binary.Leaf0863.valid)) (.cut ⟨28,58,0,29,36,[6]⟩
    .bc (.cut ⟨13,9,0,0,0,[5]⟩
    (.num 5 12 TR31.Binary.Leaf0629.groups TR31.Binary.Leaf0629.valid) (.num 6 12 TR31.Binary.Leaf0974.groups TR31.Binary.Leaf0974.valid))))) (.cut ⟨64,138,65,0,11,[7]⟩
    (.cut ⟨23,163,29,23,0,[4]⟩
    (.cut ⟨21,23,11,0,0,[]⟩
    (.num 4 13 TR31.Binary.Leaf0238.groups TR31.Binary.Leaf0238.valid) (.num 5 13 TR31.Binary.Leaf0838.groups TR31.Binary.Leaf0838.valid)) (.cut ⟨0,103,77,45,0,[6]⟩
    (.num 5 13 TR31.Binary.Leaf0920.groups TR31.Binary.Leaf0920.valid) .bc)) (.cut ⟨25,99,125,49,0,[]⟩
    (.cut ⟨9,128,0,3,0,[]⟩
    (.num 5 13 TR31.Binary.Leaf0886.groups TR31.Binary.Leaf0886.valid) (.cut ⟨0,61,30,30,0,[5]⟩
    (.num 5 12 TR31.Binary.Leaf0636.groups TR31.Binary.Leaf0636.valid) .bc)) (.cut ⟨25,0,22,0,30,[5]⟩
    .bc (.cut ⟨19,0,0,0,11,[]⟩
    (.num 6 12 TR31.Binary.Leaf1030.groups TR31.Binary.Leaf1030.valid) (.num 5 12 TR31.Binary.Leaf0530.groups TR31.Binary.Leaf0530.valid)))))) := by decide +kernel

theorem r_8_18_541 (rules : Rules) : Goal 8 18 541 :=
  fastProve rules plain (fun h => False.elim (h rfl)) test_r_8_18_541

private theorem test_r_7_21_1175 : fastRoot basic 7 21 1175 783 392 0
    ⟨7,20,782,392,0,0,[([247,251,253,254,319,351,367,375,379,381,382,575,607,623,631,635,637,638,1087,1119,1135,1143,1147,1149,1150,2111,2143,2159,2167,2171,2173,2174,4159,4191,4207,4215,4219,4221,4222,8255,8287,8303,8311,8315,8317,8318,16447,16479,16495,16503,16507,16509,16510,32831,32863,32879,32887,32891,32893,32894,65599,65631,65647,65655,65659,65661,65662,131135,131167,131183,131191,131195,131197,131198,262207,262239,262255,262263,262267,262269,262270,524351,524383,524399,524407,524411,524413,524414],1)]⟩ ⟨14,20,391,783,0,0,[([81917,81918,139263,143359,145407,146431,146943,147199,147327,147391,147423,147439,147447,147451,147453,147454,270335,274431,276479,277503,278015,278271,278399,278463,278495,278511,278519,278523,278525,278526,532479,536575,538623,539647,540159,540415,540543,540607,540639,540655,540663,540667,540669,540670],1)]⟩
    (.cut ⟨270,138,0,43,0,[0]⟩
    (.cut ⟨184,195,0,72,0,[]⟩
    (.cut ⟨114,256,0,128,0,[]⟩
    (.cut ⟨91,124,0,16,0,[]⟩
    (.cut ⟨59,113,0,44,0,[]⟩
    (.cut ⟨14,190,0,60,0,[]⟩
    (.cut ⟨24,54,0,15,0,[]⟩
    (.cut ⟨5,79,0,6,0,[]⟩
    (.num 5 12 TR31.Binary.Leaf0603.groups TR31.Binary.Leaf0603.valid) (.num 6 12 TR31.Binary.Leaf1034.groups TR31.Binary.Leaf1034.valid)) (.cut ⟨16,0,0,0,13,[4]⟩
    (.num 6 12 TR31.Binary.Leaf1014.groups TR31.Binary.Leaf1014.valid) (.num 5 12 TR31.Binary.Leaf0563.groups TR31.Binary.Leaf0563.valid))) .bc) (.cut ⟨29,0,0,0,23,[4]⟩
    (.cut ⟨0,98,9,49,0,[6]⟩
    (.cut ⟨20,0,0,0,12,[]⟩
    (.num 6 12 TR31.Binary.Leaf0998.groups TR31.Binary.Leaf0998.valid) (.num 5 12 TR31.Binary.Leaf0523.groups TR31.Binary.Leaf0523.valid)) .bc) (.cut ⟨0,44,15,0,7,[]⟩
    (.num 5 13 TR31.Binary.Leaf0649.groups TR31.Binary.Leaf0649.valid) .bc))) (.cut ⟨9,92,110,46,2,[4]⟩
    (.cut ⟨36,0,4,0,2,[7]⟩
    (.cut ⟨26,0,3,0,0,[6]⟩
    (.cut ⟨0,76,0,16,1,[]⟩
    (.num 6 12 TR31.Binary.Leaf0946.groups TR31.Binary.Leaf0946.valid) .bc) (.num 5 13 TR31.Binary.Leaf0697.groups TR31.Binary.Leaf0697.valid)) (.cut ⟨16,0,0,0,10,[]⟩
    (.num 5 13 TR31.Binary.Leaf0771.groups TR31.Binary.Leaf0771.valid) (.num 4 13 TR31.Binary.Leaf0191.groups TR31.Binary.Leaf0191.valid))) .bc)) (.cut ⟨20,0,142,0,0,[4]⟩
    (.cut ⟨50,0,0,0,0,[]⟩
    (.cut ⟨0,146,36,49,18,[]⟩
    (.cut ⟨23,0,0,0,0,[6]⟩
    (.cut ⟨0,72,9,36,0,[]⟩
    (.num 6 12 TR31.Binary.Leaf0938.groups TR31.Binary.Leaf0938.valid) .bc) (.num 5 13 TR31.Binary.Leaf0736.groups TR31.Binary.Leaf0736.valid)) .bc) (.cut ⟨20,0,0,0,22,[]⟩
    (.cut ⟨13,2,0,0,0,[7]⟩
    (.num 5 13 TR31.Binary.Leaf0797.groups TR31.Binary.Leaf0797.valid) (.num 4 13 TR31.Binary.Leaf0213.groups TR31.Binary.Leaf0213.valid)) (.num 4 14 TR31.Binary.Leaf0265.groups TR31.Binary.Leaf0265.valid))) .bc)) (.cut ⟨65,10,65,0,12,[4]⟩
    .bc (.cut ⟨0,40,184,0,0,[]⟩
    (.cut ⟨23,0,0,0,0,[]⟩
    (.cut ⟨0,65,0,0,0,[]⟩
    (.cut ⟨15,0,0,0,0,[]⟩
    (.num 5 13 TR31.Binary.Leaf0662.groups TR31.Binary.Leaf0662.valid) (.num 4 13 TR31.Binary.Leaf0208.groups TR31.Binary.Leaf0208.valid)) .bc) (.num 4 15 TR31.Binary.Leaf0380.groups TR31.Binary.Leaf0380.valid)) .bc))) (.cut ⟨65,0,341,0,32,[0,4]⟩
    (.cut ⟨42,161,0,0,22,[10]⟩
    (.cut ⟨64,0,0,0,16,[9]⟩
    (.cut ⟨49,0,0,0,2,[8]⟩
    (.cut ⟨29,0,62,0,3,[7]⟩
    (.cut ⟨21,13,15,6,0,[6]⟩
    .bc (.num 5 13 TR31.Binary.Leaf0750.groups TR31.Binary.Leaf0750.valid)) (.cut ⟨0,0,85,0,0,[]⟩
    (.num 5 13 TR31.Binary.Leaf0639.groups TR31.Binary.Leaf0639.valid) .bc)) (.cut ⟨21,0,0,0,0,[]⟩
    (.cut ⟨0,13,66,1,0,[]⟩
    (.num 5 13 TR31.Binary.Leaf0653.groups TR31.Binary.Leaf0653.valid) .bc) (.num 4 14 TR31.Binary.Leaf0256.groups TR31.Binary.Leaf0256.valid))) (.cut ⟨26,0,0,0,5,[]⟩
    (.cut ⟨0,15,111,0,0,[8]⟩
    (.cut ⟨16,0,0,0,2,[]⟩
    (.num 5 13 TR31.Binary.Leaf0740.groups TR31.Binary.Leaf0740.valid) (.num 4 13 TR31.Binary.Leaf0193.groups TR31.Binary.Leaf0193.valid)) .bc) (.num 4 15 TR31.Binary.Leaf0345.groups TR31.Binary.Leaf0345.valid))) .bc) .bc))
    (.cut ⟨270,552,0,1,0,[17]⟩
    (.cut ⟨76,501,0,99,0,[17]⟩
    (.cut ⟨33,76,0,8,0,[0]⟩
    (.num 3 17 TR31.Binary.Leaf0113.groups TR31.Binary.Leaf0113.valid) (.cut ⟨33,0,6,0,0,[0,11]⟩
    .bc (.cut ⟨24,4,6,0,0,[0]⟩
    (.num 3 15 TR31.Binary.Leaf0044.groups TR31.Binary.Leaf0044.valid) (.num 4 15 TR31.Binary.Leaf0444.groups TR31.Binary.Leaf0444.valid)))) (.cut ⟨76,60,29,23,0,[11]⟩
    .bc (.cut ⟨47,113,29,20,0,[10]⟩
    (.cut ⟨19,70,0,0,0,[]⟩
    (.num 3 15 TR31.Binary.Leaf0035.groups TR31.Binary.Leaf0035.valid) (.num 4 15 TR31.Binary.Leaf0458.groups TR31.Binary.Leaf0458.valid)) (.cut ⟨47,48,0,24,6,[9]⟩
    .bc (.cut ⟨30,16,0,8,0,[8]⟩
    (.num 4 14 TR31.Binary.Leaf0315.groups TR31.Binary.Leaf0315.valid) (.cut ⟨15,24,17,12,0,[7]⟩
    (.num 4 13 TR31.Binary.Leaf0242.groups TR31.Binary.Leaf0242.valid) (.num 5 13 TR31.Binary.Leaf0837.groups TR31.Binary.Leaf0837.valid))))))) (.cut ⟨205,110,122,49,0,[11]⟩
    .bc (.cut ⟨163,13,37,2,75,[10]⟩
    .bc (.cut ⟨98,58,79,23,0,[9]⟩
    (.cut ⟨39,100,0,0,0,[]⟩
    (.num 4 15 TR31.Binary.Leaf0495.groups TR31.Binary.Leaf0495.valid) (.cut ⟨39,4,0,2,0,[]⟩
    .bc (.cut ⟨25,0,0,0,0,[7]⟩
    (.num 4 13 TR31.Binary.Leaf0248.groups TR31.Binary.Leaf0248.valid) (.num 5 13 TR31.Binary.Leaf0870.groups TR31.Binary.Leaf0870.valid)))) (.cut ⟨51,14,144,0,0,[8]⟩
    (.cut ⟨26,74,0,10,0,[]⟩
    (.num 4 14 TR31.Binary.Leaf0299.groups TR31.Binary.Leaf0299.valid) (.cut ⟨26,0,10,0,5,[7]⟩
    .bc (.num 5 13 TR31.Binary.Leaf0875.groups TR31.Binary.Leaf0875.valid))) (.cut ⟨51,18,38,2,0,[]⟩
    .bc (.cut ⟨25,14,38,5,0,[6]⟩
    (.num 5 13 TR31.Binary.Leaf0911.groups TR31.Binary.Leaf0911.valid) (.cut ⟨7,5,64,2,0,[5]⟩
    (.num 5 12 TR31.Binary.Leaf0615.groups TR31.Binary.Leaf0615.valid) (.num 6 12 TR31.Binary.Leaf1020.groups TR31.Binary.Leaf1020.valid))))))))) := by decide +kernel

theorem r_7_21_1175 (rules : Rules) : Goal 7 21 1175 :=
  fastProve rules plain (fun h => False.elim (h rfl)) test_r_7_21_1175

private theorem test_r_9_20_1680 : fastRoot basic 9 20 1680 924 756 0
    ⟨9,19,923,756,0,0,[([2527,2543,2551,2555,2557,2558,4351,4479,4543,4575,4591,4599,4603,4605,4606,8447,8575,8639,8671,8687,8695,8699,8701,8702,16639,16767,16831,16863,16879,16887,16891,16893,16894,33023,33151,33215,33247,33263,33271,33275,33277,33278,65791,65919,65983,66015,66031,66039,66043,66045,66046,131327,131455,131519,131551,131567,131575,131579,131581,131582,262399,262527,262591,262623,262639,262647,262651,262653,262654],1)]⟩ ⟨11,19,755,924,0,0,[([6127,6135,6139,6141,6142,9215,9727,9983,10111,10175,10207,10223,10231,10235,10237,10238,17407,17919,18175,18303,18367,18399,18415,18423,18427,18429,18430,33791,34303,34559,34687,34751,34783,34799,34807,34811,34813,34814,66559,67071,67327,67455,67519,67551,67567,67575,67579,67581,67582,132095,132607,132863,132991,133055,133087,133103,133111,133115,133117,133118,263167,263679,263935,264063,264127,264159,264175,264183,264187,264189,264190],1)]⟩
    (.cut ⟨461,154,0,46,0,[12]⟩
    (.cut ⟨227,530,0,264,0,[12]⟩
    (.cut ⟨125,380,0,190,0,[12]⟩
    (.cut ⟨57,284,0,111,0,[12]⟩
    (.cut ⟨18,250,0,92,0,[12]⟩
    (.cut ⟨19,46,0,13,0,[12]⟩
    (.num 4 13 TR31.Binary.Leaf0228.groups TR31.Binary.Leaf0228.valid) (.num 5 13 TR31.Binary.Leaf0847.groups TR31.Binary.Leaf0847.valid)) (.cut ⟨18,33,0,0,18,[6]⟩
    .bc (.cut ⟨0,109,0,48,0,[]⟩
    (.num 5 12 TR31.Binary.Leaf0616.groups TR31.Binary.Leaf0616.valid) .bc))) .bc) .bc) .bc) (.cut ⟨202,25,231,12,112,[6]⟩
    .bc (.cut ⟨86,23,201,10,144,[5]⟩
    .bc (.cut ⟨44,0,63,0,4,[4]⟩
    (.cut ⟨28,0,82,0,45,[7]⟩
    .bc (.cut ⟨0,0,100,0,0,[]⟩
    (.num 5 13 TR31.Binary.Leaf0638.groups TR31.Binary.Leaf0638.valid) .bc)) (.cut ⟨21,0,0,0,8,[]⟩
    (.cut ⟨0,8,89,0,0,[7]⟩
    (.num 5 13 TR31.Binary.Leaf0728.groups TR31.Binary.Leaf0728.valid) (.num 4 13 TR31.Binary.Leaf0226.groups TR31.Binary.Leaf0226.valid)) (.num 4 14 TR31.Binary.Leaf0254.groups TR31.Binary.Leaf0254.valid))))))
    (.cut ⟨460,308,0,146,0,[13]⟩
    (.cut ⟨179,657,0,313,0,[13]⟩
    (.cut ⟨71,386,0,0,0,[13]⟩
    (.cut ⟨45,83,0,1,0,[13]⟩
    .bc (.cut ⟨24,81,0,4,0,[8]⟩
    (.num 4 14 TR31.Binary.Leaf0295.groups TR31.Binary.Leaf0295.valid) (.cut ⟨24,37,0,0,10,[7]⟩
    .bc (.num 5 13 TR31.Binary.Leaf0917.groups TR31.Binary.Leaf0917.valid)))) .bc) .bc) (.cut ⟨256,3,164,0,66,[8]⟩
    (.cut ⟨118,244,0,13,0,[5]⟩
    (.cut ⟨43,231,52,0,6,[]⟩
    (.cut ⟨24,101,0,15,1,[3]⟩
    (.num 4 14 TR31.Binary.Leaf0290.groups TR31.Binary.Leaf0290.valid) (.cut ⟨24,6,12,3,0,[7]⟩
    .bc (.num 5 13 TR31.Binary.Leaf0872.groups TR31.Binary.Leaf0872.valid))) (.cut ⟨43,115,0,57,32,[]⟩
    .bc (.cut ⟨24,0,0,0,0,[6]⟩
    (.num 5 13 TR31.Binary.Leaf0922.groups TR31.Binary.Leaf0922.valid) (.cut ⟨4,57,19,28,0,[]⟩
    (.num 5 12 TR31.Binary.Leaf0605.groups TR31.Binary.Leaf0605.valid) (.num 6 12 TR31.Binary.Leaf1037.groups TR31.Binary.Leaf1037.valid))))) (.cut ⟨57,174,76,54,38,[7]⟩
    (.cut ⟨30,114,0,16,0,[4]⟩
    (.cut ⟨15,30,38,5,0,[]⟩
    (.num 4 13 TR31.Binary.Leaf0232.groups TR31.Binary.Leaf0232.valid) (.num 5 13 TR31.Binary.Leaf0817.groups TR31.Binary.Leaf0817.valid)) (.cut ⟨30,41,0,14,0,[6]⟩
    .bc (.cut ⟨13,29,0,0,0,[5]⟩
    (.num 5 12 TR31.Binary.Leaf0622.groups TR31.Binary.Leaf0622.valid) (.num 6 12 TR31.Binary.Leaf0973.groups TR31.Binary.Leaf0973.valid)))) .bc)) .bc)) := by decide +kernel

theorem r_9_20_1680 (rules : Rules) : Goal 9 20 1680 :=
  fastProve rules plain (fun h => False.elim (h rfl)) test_r_9_20_1680

end TR31.Forest.High
