module
public import TR31.Binary.Leaves0010
public import TR31.Binary.Leaves0020
public import TR31.Binary.Leaves0030
public import TR31.Binary.Leaves0040
public import TR31.Binary.Leaves0050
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
public import TR31.Binary.Leaves0280
public import TR31.Binary.Leaves0290
public import TR31.Binary.Leaves0300
public import TR31.Binary.Leaves0310
public import TR31.Binary.Leaves0350
public import TR31.Binary.Leaves0360
public import TR31.Binary.Leaves0370
public import TR31.Binary.Leaves0380
public import TR31.Binary.Leaves0430
public import TR31.Binary.Leaves0440
public import TR31.Binary.Leaves0450
public import TR31.Binary.Leaves0460
public import TR31.Binary.Leaves0470
public import TR31.Binary.Leaves0480
public import TR31.Binary.Leaves0500
public import TR31.Binary.Leaves0510
public import TR31.Binary.Leaves0520
public import TR31.Binary.Leaves0530
public import TR31.Binary.Leaves0550
public import TR31.Binary.Leaves0560
public import TR31.Binary.Leaves0580
public import TR31.Binary.Leaves0600
public import TR31.Binary.Leaves0610
public import TR31.Binary.Leaves0620
public import TR31.Binary.Leaves0650
public import TR31.Binary.Leaves0660
public import TR31.Binary.Leaves0670
public import TR31.Binary.Leaves0680
public import TR31.Binary.Leaves0690
public import TR31.Binary.Leaves0700
public import TR31.Binary.Leaves0720
public import TR31.Binary.Leaves0730
public import TR31.Binary.Leaves0740
public import TR31.Binary.Leaves0750
public import TR31.Binary.Leaves0770
public import TR31.Binary.Leaves0790
public import TR31.Binary.Leaves0800
public import TR31.Binary.Leaves0810
public import TR31.Binary.Leaves0820
public import TR31.Binary.Leaves0830
public import TR31.Binary.Leaves0840
public import TR31.Binary.Leaves0850
public import TR31.Binary.Leaves0860
public import TR31.Binary.Leaves0870
public import TR31.Binary.Leaves0890
public import TR31.Binary.Leaves0900
public import TR31.Binary.Leaves0920
public import TR31.Binary.Leaves0930
public import TR31.Binary.Leaves0940
public import TR31.Binary.Leaves0950
public import TR31.Binary.Leaves0960
public import TR31.Binary.Leaves0970
public import TR31.Binary.Leaves0980
public import TR31.Binary.Leaves0990
public import TR31.Binary.Leaves1000
public import TR31.Forest
public import TR31.ForestFast

/- Emitted by code/orbit/forest.py. -/
@[expose] public section
namespace TR31.Forest.High
set_option maxRecDepth 85000
set_option maxHeartbeats 150000000
set_option Elab.async false

private theorem test_r_6_26_1902 : fastRoot basic 6 26 1902 1463 439 0
    ⟨6,25,1463,439,0,0,[]⟩ ⟨20,25,439,1463,0,0,[]⟩
    (.cut ⟨348,103,0,51,0,[]⟩
    (.cut ⟨262,228,0,114,0,[]⟩
    (.cut ⟨218,185,0,87,0,[]⟩
    (.cut ⟨132,376,0,188,0,[]⟩
    (.cut ⟨117,251,0,125,0,[]⟩
    (.cut ⟨93,186,0,65,0,[]⟩
    (.cut ⟨97,56,0,28,0,[]⟩
    (.cut ⟨63,105,0,34,0,[]⟩
    (.cut ⟨51,57,0,3,0,[]⟩
    (.cut ⟨30,91,0,24,0,[]⟩
    (.cut ⟨0,163,0,0,0,[]⟩
    (.cut ⟨26,1,0,0,0,[]⟩
    (.cut ⟨16,12,0,2,0,[]⟩
    (.num 6 12 TR31.Binary.Leaf0993.groups TR31.Binary.Leaf0993.valid) (.num 5 12 TR31.Binary.Leaf0560.groups TR31.Binary.Leaf0560.valid)) (.num 5 13 TR31.Binary.Leaf0691.groups TR31.Binary.Leaf0691.valid)) .bc) (.cut ⟨0,23,26,11,11,[3]⟩
    (.cut ⟨14,0,2,0,0,[7]⟩
    (.num 5 13 TR31.Binary.Leaf0800.groups TR31.Binary.Leaf0800.valid) (.num 4 13 TR31.Binary.Leaf0212.groups TR31.Binary.Leaf0212.valid)) .bc)) (.cut ⟨0,25,82,1,0,[3]⟩
    (.cut ⟨19,0,0,0,0,[]⟩
    (.cut ⟨15,0,0,0,0,[]⟩
    (.num 5 13 TR31.Binary.Leaf0793.groups TR31.Binary.Leaf0793.valid) (.num 4 13 TR31.Binary.Leaf0203.groups TR31.Binary.Leaf0203.valid)) (.num 4 14 TR31.Binary.Leaf0273.groups TR31.Binary.Leaf0273.valid)) .bc)) (.cut ⟨0,18,133,9,0,[3]⟩
    (.cut ⟨23,0,0,0,0,[]⟩
    (.cut ⟨0,69,0,0,0,[]⟩
    (.cut ⟨15,3,0,0,0,[]⟩
    (.num 5 13 TR31.Binary.Leaf0703.groups TR31.Binary.Leaf0703.valid) (.num 4 13 TR31.Binary.Leaf0199.groups TR31.Binary.Leaf0199.valid)) .bc) (.num 4 15 TR31.Binary.Leaf0379.groups TR31.Binary.Leaf0379.valid)) .bc)) (.cut ⟨31,0,0,0,15,[3]⟩
    (.cut ⟨0,29,166,14,0,[10]⟩
    (.cut ⟨25,0,0,0,5,[]⟩
    (.cut ⟨0,55,2,27,0,[8]⟩
    (.cut ⟨15,0,4,0,0,[]⟩
    (.num 5 13 TR31.Binary.Leaf0684.groups TR31.Binary.Leaf0684.valid) (.num 4 13 TR31.Binary.Leaf0211.groups TR31.Binary.Leaf0211.valid)) .bc) (.num 4 15 TR31.Binary.Leaf0358.groups TR31.Binary.Leaf0358.valid)) .bc) (.cut ⟨0,22,22,0,22,[]⟩
    (.cut ⟨7,0,0,0,0,[10]⟩
    (.num 4 15 TR31.Binary.Leaf0367.groups TR31.Binary.Leaf0367.valid) (.num 3 15 TR31.Binary.Leaf0022.groups TR31.Binary.Leaf0022.valid)) .bc))) .bc) .bc) .bc) .bc) .bc) (.cut ⟨68,0,223,0,0,[3]⟩
    .bc (.cut ⟨0,8,251,0,61,[]⟩
    (.cut ⟨0,21,65,0,32,[16]⟩
    (.cut ⟨0,11,62,0,0,[15]⟩
    (.cut ⟨15,0,0,0,0,[]⟩
    (.cut ⟨0,26,32,0,0,[]⟩
    (.cut ⟨12,0,0,0,0,[]⟩
    (.cut ⟨10,0,0,0,0,[]⟩
    (.cut ⟨9,0,0,0,0,[]⟩
    (.num 4 15 TR31.Binary.Leaf0386.groups TR31.Binary.Leaf0386.valid) (.num 3 15 TR31.Binary.Leaf0010.groups TR31.Binary.Leaf0010.valid)) (.num 3 16 TR31.Binary.Leaf0059.groups TR31.Binary.Leaf0059.valid)) (.num 3 17 TR31.Binary.Leaf0102.groups TR31.Binary.Leaf0102.valid)) .bc) (.num 3 19 TR31.Binary.Leaf0150.groups TR31.Binary.Leaf0150.valid)) .bc) .bc) .bc)))
    (.cut ⟨352,1170,0,354,0,[]⟩
    (.cut ⟨87,322,0,72,0,[]⟩
    .bc (.cut ⟨87,89,0,0,0,[17]⟩
    .bc (.cut ⟨68,161,0,13,0,[]⟩
    (.num 3 21 TR31.Binary.Leaf0174.groups TR31.Binary.Leaf0174.valid) (.cut ⟨68,62,0,31,0,[15]⟩
    .bc (.cut ⟨56,6,0,0,0,[14]⟩
    (.num 3 19 TR31.Binary.Leaf0163.groups TR31.Binary.Leaf0163.valid) (.cut ⟨43,37,12,17,0,[]⟩
    (.num 3 18 TR31.Binary.Leaf0140.groups TR31.Binary.Leaf0140.valid) (.cut ⟨43,1,0,0,0,[12]⟩
    .bc (.cut ⟨33,12,0,2,0,[]⟩
    (.num 3 16 TR31.Binary.Leaf0089.groups TR31.Binary.Leaf0089.valid) (.cut ⟨24,7,10,1,0,[10]⟩
    (.num 3 15 TR31.Binary.Leaf0043.groups TR31.Binary.Leaf0043.valid) (.num 4 15 TR31.Binary.Leaf0438.groups TR31.Binary.Leaf0438.valid)))))))))) (.cut ⟨313,369,0,6,0,[17]⟩
    .bc (.cut ⟨230,711,39,17,0,[16]⟩
    (.cut ⟨83,0,0,0,0,[]⟩
    .bc (.cut ⟨67,0,0,0,0,[]⟩
    (.num 3 20 TR31.Binary.Leaf0169.groups TR31.Binary.Leaf0169.valid) (.cut ⟨52,0,16,0,0,[]⟩
    (.num 3 19 TR31.Binary.Leaf0159.groups TR31.Binary.Leaf0159.valid) (.cut ⟨52,0,0,0,0,[]⟩
    .bc (.cut ⟨40,0,0,0,0,[]⟩
    (.num 3 17 TR31.Binary.Leaf0120.groups TR31.Binary.Leaf0120.valid) (.cut ⟨30,0,12,0,0,[]⟩
    (.num 3 16 TR31.Binary.Leaf0084.groups TR31.Binary.Leaf0084.valid) (.cut ⟨30,0,0,0,0,[]⟩
    .bc (.num 4 15 TR31.Binary.Leaf0483.groups TR31.Binary.Leaf0483.valid)))))))) (.cut ⟨212,455,0,227,38,[15]⟩
    .bc (.cut ⟨169,9,18,4,0,[14]⟩
    (.cut ⟨43,215,0,32,0,[]⟩
    .bc (.cut ⟨43,75,0,2,0,[13]⟩
    .bc (.cut ⟨31,103,0,16,0,[12]⟩
    (.num 3 17 TR31.Binary.Leaf0114.groups TR31.Binary.Leaf0114.valid) (.cut ⟨31,36,0,18,0,[11]⟩
    .bc (.cut ⟨24,9,0,0,0,[10]⟩
    (.num 3 15 TR31.Binary.Leaf0048.groups TR31.Binary.Leaf0048.valid) (.num 4 15 TR31.Binary.Leaf0469.groups TR31.Binary.Leaf0469.valid)))))) (.cut ⟨117,228,61,38,0,[13]⟩
    (.cut ⟨38,121,0,0,0,[]⟩
    (.num 3 18 TR31.Binary.Leaf0137.groups TR31.Binary.Leaf0137.valid) (.cut ⟨38,60,0,30,0,[]⟩
    .bc (.cut ⟨30,0,0,0,0,[11]⟩
    (.num 3 16 TR31.Binary.Leaf0095.groups TR31.Binary.Leaf0095.valid) (.cut ⟨21,30,8,6,0,[]⟩
    (.num 3 15 TR31.Binary.Leaf0038.groups TR31.Binary.Leaf0038.valid) (.num 4 15 TR31.Binary.Leaf0443.groups TR31.Binary.Leaf0443.valid))))) (.cut ⟨117,78,0,0,56,[12]⟩
    .bc (.cut ⟨80,116,0,19,0,[]⟩
    (.cut ⟨26,80,0,12,0,[]⟩
    (.num 3 16 TR31.Binary.Leaf0080.groups TR31.Binary.Leaf0080.valid) (.cut ⟨26,15,2,7,0,[10]⟩
    (.num 3 15 TR31.Binary.Leaf0030.groups TR31.Binary.Leaf0030.valid) (.num 4 15 TR31.Binary.Leaf0479.groups TR31.Binary.Leaf0479.valid))) (.cut ⟨51,78,37,12,0,[10]⟩
    (.cut ⟨19,70,0,0,0,[]⟩
    (.num 3 15 TR31.Binary.Leaf0035.groups TR31.Binary.Leaf0035.valid) (.num 4 15 TR31.Binary.Leaf0458.groups TR31.Binary.Leaf0458.valid)) (.cut ⟨51,36,0,0,33,[9]⟩
    .bc (.cut ⟨31,48,0,24,0,[]⟩
    (.num 4 14 TR31.Binary.Leaf0302.groups TR31.Binary.Leaf0302.valid) (.cut ⟨18,0,20,0,0,[7]⟩
    (.num 4 13 TR31.Binary.Leaf0250.groups TR31.Binary.Leaf0250.valid) (.num 5 13 TR31.Binary.Leaf0835.groups TR31.Binary.Leaf0835.valid))))))))))))) := by decide +kernel

theorem r_6_26_1902 (rules : Rules) : Goal 6 26 1902 :=
  fastProve rules plain (fun h => False.elim (h rfl)) test_r_6_26_1902

private theorem test_r_8_18_540 : fastRoot basic 8 18 540 300 240 0
    ⟨8,17,300,240,0,0,[]⟩ ⟨10,17,240,300,0,0,[]⟩
    (.cut ⟨157,0,0,0,0,[]⟩
    (.cut ⟨68,198,0,23,0,[]⟩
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
    .bc (.num 5 12 TR31.Binary.Leaf0556.groups TR31.Binary.Leaf0556.valid)) (.num 5 13 TR31.Binary.Leaf0659.groups TR31.Binary.Leaf0659.valid)))) (.cut ⟨81,0,0,0,18,[]⟩
    (.cut ⟨53,0,0,0,38,[6]⟩
    (.cut ⟨23,0,24,0,12,[5]⟩
    .bc (.cut ⟨0,0,62,0,0,[]⟩
    (.num 6 12 TR31.Binary.Leaf0923.groups TR31.Binary.Leaf0923.valid) .bc)) (.cut ⟨27,0,0,0,20,[]⟩
    (.cut ⟨16,0,0,0,0,[5]⟩
    (.num 6 12 TR31.Binary.Leaf0994.groups TR31.Binary.Leaf0994.valid) (.num 5 12 TR31.Binary.Leaf0566.groups TR31.Binary.Leaf0566.valid)) (.num 5 13 TR31.Binary.Leaf0673.groups TR31.Binary.Leaf0673.valid))) (.cut ⟨37,0,0,0,28,[]⟩
    (.cut ⟨23,0,0,0,8,[6]⟩
    (.cut ⟨0,54,29,0,1,[5]⟩
    (.num 6 12 TR31.Binary.Leaf0937.groups TR31.Binary.Leaf0937.valid) (.num 5 12 TR31.Binary.Leaf0589.groups TR31.Binary.Leaf0589.valid)) (.num 5 13 TR31.Binary.Leaf0737.groups TR31.Binary.Leaf0737.valid)) (.cut ⟨16,0,0,0,5,[]⟩
    (.num 5 13 TR31.Binary.Leaf0759.groups TR31.Binary.Leaf0759.valid) (.num 4 13 TR31.Binary.Leaf0192.groups TR31.Binary.Leaf0192.valid)))))
    (.cut ⟨124,300,0,61,0,[]⟩
    (.cut ⟨65,124,0,12,0,[]⟩
    (.cut ⟨31,65,0,22,0,[]⟩
    (.num 4 14 TR31.Binary.Leaf0302.groups TR31.Binary.Leaf0302.valid) (.cut ⟨18,21,20,10,0,[7]⟩
    (.num 4 13 TR31.Binary.Leaf0249.groups TR31.Binary.Leaf0249.valid) (.num 5 13 TR31.Binary.Leaf0834.groups TR31.Binary.Leaf0834.valid))) (.cut ⟨28,100,51,9,0,[7]⟩
    (.cut ⟨21,40,0,0,0,[]⟩
    (.num 4 13 TR31.Binary.Leaf0238.groups TR31.Binary.Leaf0238.valid) (.num 5 13 TR31.Binary.Leaf0863.groups TR31.Binary.Leaf0863.valid)) (.cut ⟨28,58,0,29,36,[6]⟩
    .bc (.cut ⟨13,9,0,0,0,[5]⟩
    (.num 5 12 TR31.Binary.Leaf0629.groups TR31.Binary.Leaf0629.valid) (.num 6 12 TR31.Binary.Leaf0974.groups TR31.Binary.Leaf0974.valid))))) (.cut ⟨64,92,104,2,0,[7]⟩
    (.cut ⟨20,211,12,30,0,[]⟩
    (.cut ⟨24,20,0,0,0,[]⟩
    (.num 4 13 TR31.Binary.Leaf0240.groups TR31.Binary.Leaf0240.valid) (.num 5 13 TR31.Binary.Leaf0853.groups TR31.Binary.Leaf0853.valid)) (.cut ⟨0,151,26,40,13,[6]⟩
    (.num 5 13 TR31.Binary.Leaf0812.groups TR31.Binary.Leaf0812.valid) .bc)) (.cut ⟨64,6,0,3,0,[6]⟩
    .bc (.cut ⟨32,0,0,0,0,[5]⟩
    (.cut ⟨12,37,0,0,0,[]⟩
    (.num 5 12 TR31.Binary.Leaf0608.groups TR31.Binary.Leaf0608.valid) (.num 6 12 TR31.Binary.Leaf0981.groups TR31.Binary.Leaf0981.valid)) (.cut ⟨19,1,0,0,16,[]⟩
    (.num 6 12 TR31.Binary.Leaf0975.groups TR31.Binary.Leaf0975.valid) (.num 5 12 TR31.Binary.Leaf0528.groups TR31.Binary.Leaf0528.valid)))))) := by decide +kernel

theorem r_8_18_540 (rules : Rules) : Goal 8 18 540 :=
  fastProve rules plain (fun h => False.elim (h rfl)) test_r_8_18_540

private theorem test_r_7_19_593 : fastRoot basic 7 19 593 361 218 7
    ⟨7,18,361,218,0,0,[([127,191,223,239,247,251,253,254,319,351,367,375,379,381,382,415,431,439,443,445,446,463,471,475,477,478,575,607,623,631,635,637,638,671,799,911,919,923,925,926,1087,1119,1135,1143,1147,1149,1150,1183,1311,1423,1431,1435,1437,1438,2111,2143,2159,2167,2171,2173,2174,2207,2335,2447,2455,2459,2461,2462,4159,4191,4207,4215,4219,4221,4222,4255,4383,4495,4503,4507,4509,4510,8255,8287,8303,8311,8315,8317,8318,8351,8479,8591,8599,8603,8605,8606,16447,16479,16495,16503,16507,16509,16510,16543,16671,16783,16791,16795,16797,16798,32831,32863,32879,32887,32891,32893,32894,32927,33055,33167,33175,33179,33181,33182,65599,65631,65647,65655,65659,65661,65662,65695,65823,65935,65943,65947,65949,65950,131135,131167,131183,131191,131195,131197,131198,131231,131359,131471,131479,131483,131485,131486],6),([382,415,431,439,443,445,446,463,471,475,477,478,575,607,623,631,635,637,638,671,799,911,919,923,925,926,1087,1119,1135,1143,1147,1149,1150,1183,1311,1423,1431,1435,1437,1438,2111,2143,2159,2167,2171,2173,2174,2207,2335,2447,2455,2459,2461,2462,4159,4191,4207,4215,4219,4221,4222,4255,4383,4495,4503,4507,4509,4510,8255,8287,8303,8311,8315,8317,8318,8351,8479,8591,8599,8603,8605,8606,16447,16479,16495,16503,16507,16509,16510,16543,16671,16783,16791,16795,16797,16798,32831,32863,32879,32887,32891,32893,32894,32927,33055,33167,33175,33179,33181,33182,65599,65631,65647,65655,65659,65661,65662,65695,65823,65935,65943,65947,65949,65950,131135,131167,131183,131191,131195,131197,131198,131231,131359,131471,131479,131483,131485,131486],1)]⟩ ⟨12,18,218,361,0,0,[([261729,261730,261732,261736,261744,261793,261825,261856,261921,261953,261984,262017,262018,262020,262024,262032,262048,262080],6),([261736,261744,261793,261825,261856,261921,261953,261984,262017,262018,262020,262024,262032,262048,262080],1)]⟩
    (.cut ⟨145,41,0,18,0,[5,8]⟩
    (.cut ⟨88,105,0,52,0,[6,5]⟩
    (.cut ⟨60,99,0,36,0,[5,5]⟩
    (.cut ⟨0,273,0,32,0,[]⟩
    (.cut ⟨34,0,0,0,0,[]⟩
    (.cut ⟨15,34,0,11,0,[]⟩
    (.num 5 12 TR31.Binary.Leaf0614.groups TR31.Binary.Leaf0614.valid) (.num 6 12 TR31.Binary.Leaf0962.groups TR31.Binary.Leaf0962.valid)) (.cut ⟨19,0,0,0,10,[]⟩
    (.num 6 12 TR31.Binary.Leaf0965.groups TR31.Binary.Leaf0965.valid) (.num 5 12 TR31.Binary.Leaf0536.groups TR31.Binary.Leaf0536.valid))) .bc) (.cut ⟨31,0,0,0,8,[6,4]⟩
    (.cut ⟨0,91,26,22,13,[6,6]⟩
    (.cut ⟨17,3,0,1,0,[6,5]⟩
    (.num 6 12 TR31.Binary.Leaf0982.groups TR31.Binary.Leaf0982.valid) (.num 5 12 TR31.Binary.Leaf0553.groups TR31.Binary.Leaf0553.valid)) .bc) (.cut ⟨16,0,0,0,0,[]⟩
    (.num 5 13 TR31.Binary.Leaf0808.groups TR31.Binary.Leaf0808.valid) (.num 4 13 TR31.Binary.Leaf0186.groups TR31.Binary.Leaf0186.valid)))) (.cut ⟨34,0,0,0,21,[0,0,4]⟩
    (.cut ⟨0,93,86,46,0,[6,7]⟩
    (.cut ⟨27,0,0,0,10,[6]⟩
    (.cut ⟨18,0,0,0,0,[6,5]⟩
    (.num 6 12 TR31.Binary.Leaf1004.groups TR31.Binary.Leaf1004.valid) (.num 5 12 TR31.Binary.Leaf0551.groups TR31.Binary.Leaf0551.valid)) (.num 5 13 TR31.Binary.Leaf0674.groups TR31.Binary.Leaf0674.valid)) .bc) (.cut ⟨13,0,0,0,21,[0,0]⟩
    (.cut ⟨0,43,6,0,2,[5,7]⟩
    (.num 5 13 TR31.Binary.Leaf0753.groups TR31.Binary.Leaf0753.valid) .bc) (.num 4 14 TR31.Binary.Leaf0288.groups TR31.Binary.Leaf0288.valid)))) (.cut ⟨57,2,0,1,16,[5,0,4]⟩
    (.cut ⟨47,15,0,2,0,[5,4,8]⟩
    (.cut ⟨0,42,200,11,0,[]⟩
    (.cut ⟨24,0,0,0,0,[]⟩
    (.cut ⟨17,0,0,0,0,[]⟩
    .bc (.num 5 12 TR31.Binary.Leaf0514.groups TR31.Binary.Leaf0514.valid)) (.num 5 13 TR31.Binary.Leaf0723.groups TR31.Binary.Leaf0723.valid)) .bc) (.cut ⟨20,0,0,0,12,[4,3]⟩
    (.cut ⟨0,26,39,0,0,[7]⟩
    (.num 5 13 TR31.Binary.Leaf0667.groups TR31.Binary.Leaf0667.valid) .bc) (.num 4 14 TR31.Binary.Leaf0257.groups TR31.Binary.Leaf0257.valid))) (.cut ⟨18,0,0,0,11,[0,0,3]⟩
    (.cut ⟨0,43,52,0,4,[8]⟩
    (.cut ⟨15,0,0,0,0,[7]⟩
    (.num 5 13 TR31.Binary.Leaf0720.groups TR31.Binary.Leaf0720.valid) (.num 4 13 TR31.Binary.Leaf0209.groups TR31.Binary.Leaf0209.valid)) (.num 4 14 TR31.Binary.Leaf0292.groups TR31.Binary.Leaf0292.valid)) (.num 4 15 TR31.Binary.Leaf0369.groups TR31.Binary.Leaf0369.valid))))
    (.cut ⟨131,361,0,39,0,[5,5]⟩
    (.cut ⟨57,131,0,19,0,[0]⟩
    (.cut ⟨20,64,0,0,0,[]⟩
    (.num 3 15 TR31.Binary.Leaf0036.groups TR31.Binary.Leaf0036.valid) (.num 4 15 TR31.Binary.Leaf0456.groups TR31.Binary.Leaf0456.valid)) (.cut ⟨34,93,30,20,0,[4,9]⟩
    (.num 4 15 TR31.Binary.Leaf0509.groups TR31.Binary.Leaf0509.valid) (.cut ⟨34,0,23,0,0,[4,8]⟩
    .bc (.cut ⟨18,20,23,10,0,[]⟩
    (.num 4 13 TR31.Binary.Leaf0235.groups TR31.Binary.Leaf0235.valid) (.num 5 13 TR31.Binary.Leaf0824.groups TR31.Binary.Leaf0824.valid))))) (.cut ⟨77,230,69,0,0,[0,5,9]⟩
    (.cut ⟨54,13,0,6,0,[5,0]⟩
    .bc (.cut ⟨35,0,0,0,0,[4,8]⟩
    (.num 4 14 TR31.Binary.Leaf0310.groups TR31.Binary.Leaf0310.valid) (.cut ⟨19,6,19,3,0,[]⟩
    (.num 4 13 TR31.Binary.Leaf0236.groups TR31.Binary.Leaf0236.valid) (.num 5 13 TR31.Binary.Leaf0831.groups TR31.Binary.Leaf0831.valid)))) (.cut ⟨77,79,0,39,59,[3,4]⟩
    .bc (.cut ⟨45,0,0,0,0,[7]⟩
    (.cut ⟨15,85,0,4,0,[]⟩
    (.num 4 13 TR31.Binary.Leaf0231.groups TR31.Binary.Leaf0231.valid) (.num 5 13 TR31.Binary.Leaf0849.groups TR31.Binary.Leaf0849.valid)) (.cut ⟨17,39,32,5,0,[]⟩
    (.num 5 13 TR31.Binary.Leaf0895.groups TR31.Binary.Leaf0895.valid) (.cut ⟨0,14,60,0,0,[5]⟩
    (.num 5 12 TR31.Binary.Leaf0619.groups TR31.Binary.Leaf0619.valid) .bc)))))) := by decide +kernel

theorem r_7_19_593 (rules : Rules) : Goal 7 19 593 :=
  fastProve rules plain (fun h => False.elim (h rfl)) test_r_7_19_593

private theorem test_r_7_18_408 : fastRoot basic 7 18 408 230 158 10
    ⟨7,17,230,158,0,0,[([127,191,223,239,247,251,253,254,319,351,367,375,379,381,382,415,431,439,443,445,446,463,471,475,477,478,575,607,623,631,635,637,638,671,799,911,919,923,925,926,1087,1119,1135,1143,1147,1149,1150,1183,1311,1423,1431,1435,1437,1438,2111,2143,2159,2167,2171,2173,2174,2207,2335,2447,2455,2459,2461,2462,4159,4191,4207,4215,4219,4221,4222,4255,4383,4495,4503,4507,4509,4510,8255,8287,8303,8311,8315,8317,8318,8351,8479,8591,8599,8603,8605,8606,16447,16479,16495,16503,16507,16509,16510,16543,16671,16783,16791,16795,16797,16798,32831,32863,32879,32887,32891,32893,32894,32927,33055,33167,33175,33179,33181,33182,65599,65631,65647,65655,65659,65661,65662,65695,65823,65935,65943,65947,65949,65950],10)]⟩ ⟨11,17,158,230,0,0,[([130657,130658,130660,130664,130672,130721,130753,130784,130849,130881,130912,130945,130946,130948,130952,130960,130976,131008],10)]⟩
    (.cut ⟨98,29,0,2,0,[5]⟩
    (.cut ⟨61,42,0,3,0,[6]⟩
    (.cut ⟨43,47,0,12,0,[5]⟩
    (.cut ⟨0,180,0,0,0,[]⟩
    (.cut ⟨8,72,0,21,0,[]⟩
    (.num 5 12 TR31.Binary.Leaf0607.groups TR31.Binary.Leaf0607.valid) (.num 6 12 TR31.Binary.Leaf1007.groups TR31.Binary.Leaf1007.valid)) .bc) (.cut ⟨25,0,0,0,13,[4]⟩
    (.cut ⟨0,70,0,35,0,[5]⟩
    (.num 6 12 TR31.Binary.Leaf0957.groups TR31.Binary.Leaf0957.valid) .bc) (.num 5 13 TR31.Binary.Leaf0706.groups TR31.Binary.Leaf0706.valid))) (.cut ⟨27,0,0,0,30,[0,4]⟩
    (.cut ⟨0,76,5,0,3,[6]⟩
    (.cut ⟨19,0,0,0,0,[5]⟩
    (.num 6 12 TR31.Binary.Leaf0966.groups TR31.Binary.Leaf0966.valid) (.num 5 12 TR31.Binary.Leaf0538.groups TR31.Binary.Leaf0538.valid)) .bc) (.cut ⟨6,1,0,0,6,[0]⟩
    (.num 5 13 TR31.Binary.Leaf0754.groups TR31.Binary.Leaf0754.valid) (.num 4 13 TR31.Binary.Leaf0217.groups TR31.Binary.Leaf0217.valid)))) (.cut ⟨41,0,0,0,13,[5,4]⟩
    (.cut ⟨36,0,0,0,14,[5,7]⟩
    (.cut ⟨21,20,0,10,22,[6]⟩
    .bc (.num 5 13 TR31.Binary.Leaf0749.groups TR31.Binary.Leaf0749.valid)) (.cut ⟨16,0,0,0,0,[]⟩
    (.num 5 13 TR31.Binary.Leaf0775.groups TR31.Binary.Leaf0775.valid) (.num 4 13 TR31.Binary.Leaf0191.groups TR31.Binary.Leaf0191.valid))) (.cut ⟨10,0,0,0,11,[0]⟩
    (.cut ⟨15,0,0,0,0,[7]⟩
    (.num 5 13 TR31.Binary.Leaf0804.groups TR31.Binary.Leaf0804.valid) (.num 4 13 TR31.Binary.Leaf0208.groups TR31.Binary.Leaf0208.valid)) (.num 4 14 TR31.Binary.Leaf0266.groups TR31.Binary.Leaf0266.valid))))
    (.cut ⟨92,230,0,40,0,[5]⟩
    (.cut ⟨42,92,0,13,0,[0]⟩
    (.num 4 15 TR31.Binary.Leaf0508.groups TR31.Binary.Leaf0508.valid) (.cut ⟨23,66,24,0,0,[4,8]⟩
    (.num 4 14 TR31.Binary.Leaf0308.groups TR31.Binary.Leaf0308.valid) (.cut ⟨23,39,7,19,0,[4]⟩
    .bc (.num 5 13 TR31.Binary.Leaf0878.groups TR31.Binary.Leaf0878.valid)))) (.cut ⟨46,150,66,5,0,[0,8]⟩
    (.cut ⟨26,86,0,1,0,[5]⟩
    (.num 4 14 TR31.Binary.Leaf0306.groups TR31.Binary.Leaf0306.valid) (.cut ⟨26,0,10,0,0,[4,7]⟩
    .bc (.num 5 13 TR31.Binary.Leaf0874.groups TR31.Binary.Leaf0874.valid))) (.cut ⟨46,32,37,1,0,[4,7]⟩
    .bc (.cut ⟨19,35,37,17,0,[6]⟩
    (.num 5 13 TR31.Binary.Leaf0903.groups TR31.Binary.Leaf0903.valid) (.cut ⟨19,0,0,0,18,[5]⟩
    .bc (.num 6 12 TR31.Binary.Leaf0948.groups TR31.Binary.Leaf0948.valid)))))) := by decide +kernel

theorem r_7_18_408 (rules : Rules) : Goal 7 18 408 :=
  fastProve rules plain (fun h => False.elim (h rfl)) test_r_7_18_408

end TR31.Forest.High
