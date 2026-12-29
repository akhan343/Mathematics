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
public import TR31.Binary.Leaves0150
public import TR31.Binary.Leaves0160
public import TR31.Binary.Leaves0170
public import TR31.Binary.Leaves0180
public import TR31.Binary.Leaves0190
public import TR31.Binary.Leaves0200
public import TR31.Binary.Leaves0210
public import TR31.Binary.Leaves0220
public import TR31.Binary.Leaves0230
public import TR31.Binary.Leaves0240
public import TR31.Binary.Leaves0250
public import TR31.Binary.Leaves0260
public import TR31.Binary.Leaves0270
public import TR31.Binary.Leaves0300
public import TR31.Binary.Leaves0310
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
public import TR31.Binary.Leaves0420
public import TR31.Binary.Leaves0440
public import TR31.Binary.Leaves0450
public import TR31.Binary.Leaves0460
public import TR31.Binary.Leaves0470
public import TR31.Binary.Leaves0480
public import TR31.Binary.Leaves0500
public import TR31.Binary.Leaves0510
public import TR31.Binary.Leaves0520
public import TR31.Binary.Leaves0530
public import TR31.Binary.Leaves0540
public import TR31.Binary.Leaves0550
public import TR31.Binary.Leaves0560
public import TR31.Binary.Leaves0600
public import TR31.Binary.Leaves0610
public import TR31.Binary.Leaves0630
public import TR31.Binary.Leaves0640
public import TR31.Binary.Leaves0650
public import TR31.Binary.Leaves0660
public import TR31.Binary.Leaves0670
public import TR31.Binary.Leaves0680
public import TR31.Binary.Leaves0690
public import TR31.Binary.Leaves0700
public import TR31.Binary.Leaves0710
public import TR31.Binary.Leaves0740
public import TR31.Binary.Leaves0750
public import TR31.Binary.Leaves0760
public import TR31.Binary.Leaves0770
public import TR31.Binary.Leaves0780
public import TR31.Binary.Leaves0790
public import TR31.Binary.Leaves0800
public import TR31.Binary.Leaves0830
public import TR31.Binary.Leaves0840
public import TR31.Binary.Leaves0850
public import TR31.Binary.Leaves0860
public import TR31.Binary.Leaves0880
public import TR31.Binary.Leaves0910
public import TR31.Binary.Leaves0960
public import TR31.Binary.Leaves0970
public import TR31.Binary.Leaves0980
public import TR31.Binary.Leaves0990
public import TR31.Forest
public import TR31.ForestFast

/- Emitted by code/orbit/forest.py. -/
@[expose] public section
namespace TR31.Forest.High
set_option maxRecDepth 85000
set_option maxHeartbeats 150000000
set_option Elab.async false

private theorem test_r_7_20_843 : fastRoot basic 7 20 843 548 295 0
    ⟨7,19,547,295,0,0,[([1149,1150,2111,2143,2159,2167,2171,2173,2174,4159,4191,4207,4215,4219,4221,4222,8255,8287,8303,8311,8315,8317,8318,16447,16479,16495,16503,16507,16509,16510,32831,32863,32879,32887,32891,32893,32894,65599,65631,65647,65655,65659,65661,65662,131135,131167,131183,131191,131195,131197,131198,262207,262239,262255,262263,262267,262269,262270],1)]⟩ ⟨13,19,294,548,0,0,[([16367,16375,16379,16381,16382,20479,22527,23551,24063,24319,24447,24511,24543,24559,24567,24571,24573,24574,36863,38911,39935,40447,40703,40831,40895,40927,40943,40951,40955,40957,40958,69631,71679,72703,73215,73471,73599,73663,73695,73711,73719,73723,73725,73726,135167,137215,138239,138751,139007,139135,139199,139231,139247,139255,139259,139261,139262,266239,268287,269311,269823,270079,270207,270271,270303,270319,270327,270331,270333,270334],1)]⟩
    (.cut ⟨201,96,0,27,0,[0]⟩
    (.cut ⟨132,155,0,72,0,[9]⟩
    (.cut ⟨90,127,0,0,0,[9]⟩
    (.cut ⟨59,113,0,53,0,[9]⟩
    (.cut ⟨0,286,0,143,0,[9]⟩
    (.cut ⟨33,0,0,0,0,[9]⟩
    (.cut ⟨13,33,0,16,0,[9]⟩
    (.num 5 12 TR31.Binary.Leaf0609.groups TR31.Binary.Leaf0609.valid) (.num 6 12 TR31.Binary.Leaf0971.groups TR31.Binary.Leaf0971.valid)) (.cut ⟨19,0,0,0,0,[]⟩
    (.num 6 12 TR31.Binary.Leaf0970.groups TR31.Binary.Leaf0970.valid) (.num 5 12 TR31.Binary.Leaf0535.groups TR31.Binary.Leaf0535.valid))) .bc) (.cut ⟨27,3,0,1,5,[4]⟩
    (.cut ⟨0,84,27,42,0,[6]⟩
    (.cut ⟨20,0,0,0,0,[]⟩
    (.num 6 12 TR31.Binary.Leaf0985.groups TR31.Binary.Leaf0985.valid) (.num 5 12 TR31.Binary.Leaf0524.groups TR31.Binary.Leaf0524.valid)) .bc) (.cut ⟨0,47,16,0,4,[3]⟩
    (.num 5 13 TR31.Binary.Leaf0666.groups TR31.Binary.Leaf0666.valid) (.num 4 13 TR31.Binary.Leaf0223.groups TR31.Binary.Leaf0223.valid)))) (.cut ⟨9,101,111,4,6,[]⟩
    (.cut ⟨36,0,0,0,0,[7]⟩
    (.cut ⟨27,0,0,0,1,[]⟩
    (.cut ⟨18,0,2,0,1,[5]⟩
    .bc (.num 5 12 TR31.Binary.Leaf0548.groups TR31.Binary.Leaf0548.valid)) (.num 5 13 TR31.Binary.Leaf0669.groups TR31.Binary.Leaf0669.valid)) (.cut ⟨16,0,0,0,8,[]⟩
    (.num 5 13 TR31.Binary.Leaf0772.groups TR31.Binary.Leaf0772.valid) (.num 4 13 TR31.Binary.Leaf0191.groups TR31.Binary.Leaf0191.valid))) .bc)) (.cut ⟨54,0,0,0,1,[4]⟩
    (.cut ⟨42,0,79,0,28,[8]⟩
    .bc (.cut ⟨21,0,0,0,35,[]⟩
    (.cut ⟨0,10,46,5,0,[7]⟩
    (.num 5 13 TR31.Binary.Leaf0761.groups TR31.Binary.Leaf0761.valid) .bc) (.num 4 14 TR31.Binary.Leaf0253.groups TR31.Binary.Leaf0253.valid))) (.cut ⟨0,57,77,0,0,[]⟩
    (.cut ⟨19,0,0,0,0,[]⟩
    (.cut ⟨15,0,0,0,0,[]⟩
    (.num 5 13 TR31.Binary.Leaf0763.groups TR31.Binary.Leaf0763.valid) (.num 4 13 TR31.Binary.Leaf0205.groups TR31.Binary.Leaf0205.valid)) (.num 4 14 TR31.Binary.Leaf0275.groups TR31.Binary.Leaf0275.valid)) (.num 4 15 TR31.Binary.Leaf0427.groups TR31.Binary.Leaf0427.valid)))) (.cut ⟨78,21,0,0,7,[0,4]⟩
    (.cut ⟨23,126,117,63,87,[8,9]⟩
    (.cut ⟨41,0,0,0,12,[8,8]⟩
    (.cut ⟨37,0,0,0,31,[8,7]⟩
    (.cut ⟨22,0,0,0,19,[8,6]⟩
    .bc (.num 5 13 TR31.Binary.Leaf0746.groups TR31.Binary.Leaf0746.valid)) (.cut ⟨16,0,0,0,17,[]⟩
    (.num 5 13 TR31.Binary.Leaf0758.groups TR31.Binary.Leaf0758.valid) (.num 4 13 TR31.Binary.Leaf0192.groups TR31.Binary.Leaf0192.valid))) (.cut ⟨22,0,0,0,0,[]⟩
    (.cut ⟨0,11,94,0,26,[]⟩
    (.num 5 13 TR31.Binary.Leaf0783.groups TR31.Binary.Leaf0783.valid) .bc) (.num 4 14 TR31.Binary.Leaf0252.groups TR31.Binary.Leaf0252.valid))) .bc) (.cut ⟨30,0,0,0,21,[0]⟩
    (.cut ⟨0,47,81,0,0,[8,9]⟩
    (.cut ⟨20,0,0,0,9,[8]⟩
    (.cut ⟨0,44,1,5,1,[8,7]⟩
    (.num 5 13 TR31.Binary.Leaf0655.groups TR31.Binary.Leaf0655.valid) .bc) (.num 4 14 TR31.Binary.Leaf0263.groups TR31.Binary.Leaf0263.valid)) .bc) (.cut ⟨9,0,0,0,0,[0]⟩
    (.num 4 15 TR31.Binary.Leaf0398.groups TR31.Binary.Leaf0398.valid) (.num 3 15 TR31.Binary.Leaf0009.groups TR31.Binary.Leaf0009.valid)))))
    (.cut ⟨190,493,0,177,0,[14]⟩
    (.cut ⟨67,245,0,40,0,[14]⟩
    (.cut ⟨27,67,0,12,0,[14]⟩
    (.num 3 16 TR31.Binary.Leaf0078.groups TR31.Binary.Leaf0078.valid) (.cut ⟨27,3,3,1,0,[10]⟩
    (.num 3 15 TR31.Binary.Leaf0032.groups TR31.Binary.Leaf0032.valid) (.num 4 15 TR31.Binary.Leaf0476.groups TR31.Binary.Leaf0476.valid))) (.cut ⟨67,0,17,0,7,[10]⟩
    .bc (.cut ⟨42,40,17,13,0,[]⟩
    (.num 4 15 TR31.Binary.Leaf0502.groups TR31.Binary.Leaf0502.valid) (.cut ⟨23,14,42,0,0,[8]⟩
    (.num 4 14 TR31.Binary.Leaf0308.groups TR31.Binary.Leaf0308.valid) (.cut ⟨23,13,15,6,12,[]⟩
    .bc (.num 5 13 TR31.Binary.Leaf0869.groups TR31.Binary.Leaf0869.valid)))))) (.cut ⟨125,139,84,46,10,[10]⟩
    (.cut ⟨65,61,0,0,0,[3]⟩
    .bc (.cut ⟨40,61,10,30,0,[]⟩
    (.num 4 15 TR31.Binary.Leaf0501.groups TR31.Binary.Leaf0501.valid) (.cut ⟨23,1,35,0,0,[8]⟩
    (.num 4 14 TR31.Binary.Leaf0314.groups TR31.Binary.Leaf0314.valid) (.cut ⟨23,15,26,7,11,[]⟩
    .bc (.num 5 13 TR31.Binary.Leaf0840.groups TR31.Binary.Leaf0840.valid))))) (.cut ⟨76,112,149,56,0,[9]⟩
    (.cut ⟨49,24,0,2,0,[]⟩
    .bc (.cut ⟨29,20,0,10,0,[8]⟩
    (.num 4 14 TR31.Binary.Leaf0302.groups TR31.Binary.Leaf0302.valid) (.cut ⟨29,0,0,0,10,[7]⟩
    .bc (.num 5 13 TR31.Binary.Leaf0888.groups TR31.Binary.Leaf0888.valid)))) (.cut ⟨76,45,0,0,99,[8]⟩
    .bc (.cut ⟨38,101,0,26,0,[]⟩
    (.cut ⟨22,38,0,4,0,[]⟩
    (.num 4 13 TR31.Binary.Leaf0239.groups TR31.Binary.Leaf0239.valid) (.num 5 13 TR31.Binary.Leaf0858.groups TR31.Binary.Leaf0858.valid)) (.cut ⟨14,49,38,24,0,[6]⟩
    (.num 5 13 TR31.Binary.Leaf0916.groups TR31.Binary.Leaf0916.valid) (.cut ⟨0,14,62,4,0,[5]⟩
    (.num 5 12 TR31.Binary.Leaf0632.groups TR31.Binary.Leaf0632.valid) .bc))))))) := by decide +kernel

theorem r_7_20_843 (rules : Rules) : Goal 7 20 843 :=
  fastProve rules plain (fun h => False.elim (h rfl)) test_r_7_20_843

private theorem test_r_7_21_1174 : fastRoot basic 7 21 1174 783 391 0
    ⟨7,20,783,391,0,0,[]⟩ ⟨14,20,391,783,0,0,[]⟩
    (.cut ⟨261,192,0,38,0,[]⟩
    (.cut ⟨179,228,0,114,0,[]⟩
    (.cut ⟨131,160,0,56,0,[]⟩
    (.cut ⟨87,129,0,40,0,[]⟩
    (.cut ⟨59,111,0,41,0,[]⟩
    (.cut ⟨0,277,0,0,0,[]⟩
    (.cut ⟨33,5,0,2,0,[]⟩
    (.cut ⟨14,39,0,13,0,[]⟩
    (.num 5 12 TR31.Binary.Leaf0613.groups TR31.Binary.Leaf0613.valid) (.num 6 12 TR31.Binary.Leaf0967.groups TR31.Binary.Leaf0967.valid)) (.cut ⟨19,0,0,0,0,[4]⟩
    (.num 6 12 TR31.Binary.Leaf0969.groups TR31.Binary.Leaf0969.valid) (.num 5 12 TR31.Binary.Leaf0527.groups TR31.Binary.Leaf0527.valid))) .bc) (.cut ⟨30,0,0,0,9,[4]⟩
    (.cut ⟨0,91,24,24,12,[6]⟩
    (.cut ⟨17,4,0,2,1,[5]⟩
    (.num 6 12 TR31.Binary.Leaf0983.groups TR31.Binary.Leaf0983.valid) (.num 5 12 TR31.Binary.Leaf0552.groups TR31.Binary.Leaf0552.valid)) .bc) (.cut ⟨0,38,29,0,0,[]⟩
    (.num 5 13 TR31.Binary.Leaf0645.groups TR31.Binary.Leaf0645.valid) .bc))) (.cut ⟨9,49,112,24,2,[4]⟩
    (.cut ⟨36,0,4,0,2,[7]⟩
    (.cut ⟨26,0,3,0,0,[6]⟩
    (.cut ⟨16,7,0,3,0,[]⟩
    .bc (.num 5 12 TR31.Binary.Leaf0559.groups TR31.Binary.Leaf0559.valid)) (.num 5 13 TR31.Binary.Leaf0695.groups TR31.Binary.Leaf0695.valid)) (.cut ⟨16,0,0,0,2,[]⟩
    (.num 5 13 TR31.Binary.Leaf0773.groups TR31.Binary.Leaf0773.valid) (.num 4 13 TR31.Binary.Leaf0191.groups TR31.Binary.Leaf0191.valid))) .bc)) (.cut ⟨23,18,212,9,0,[4]⟩
    (.cut ⟨48,0,0,0,0,[]⟩
    (.cut ⟨0,157,0,63,0,[]⟩
    (.cut ⟨26,0,0,0,0,[]⟩
    (.cut ⟨18,0,0,0,0,[]⟩
    (.num 6 12 TR31.Binary.Leaf0960.groups TR31.Binary.Leaf0960.valid) (.num 5 12 TR31.Binary.Leaf0550.groups TR31.Binary.Leaf0550.valid)) (.num 5 13 TR31.Binary.Leaf0699.groups TR31.Binary.Leaf0699.valid)) .bc) (.cut ⟨21,0,0,0,5,[]⟩
    (.cut ⟨0,10,50,1,0,[7]⟩
    (.num 5 13 TR31.Binary.Leaf0665.groups TR31.Binary.Leaf0665.valid) .bc) (.num 4 14 TR31.Binary.Leaf0255.groups TR31.Binary.Leaf0255.valid))) .bc)) (.cut ⟨42,0,170,0,56,[4]⟩
    (.cut ⟨61,0,0,0,4,[9]⟩
    (.cut ⟨9,108,109,3,0,[8]⟩
    (.cut ⟨37,0,0,0,2,[]⟩
    (.cut ⟨0,115,0,28,0,[6]⟩
    (.cut ⟨19,0,0,0,1,[]⟩
    (.num 6 12 TR31.Binary.Leaf0988.groups TR31.Binary.Leaf0988.valid) (.num 5 12 TR31.Binary.Leaf0532.groups TR31.Binary.Leaf0532.valid)) .bc) (.cut ⟨16,0,0,0,15,[]⟩
    (.num 5 13 TR31.Binary.Leaf0757.groups TR31.Binary.Leaf0757.valid) (.num 4 13 TR31.Binary.Leaf0192.groups TR31.Binary.Leaf0192.valid))) .bc) (.cut ⟨26,0,0,0,20,[]⟩
    (.cut ⟨0,13,92,6,0,[8]⟩
    (.cut ⟨16,0,0,0,10,[]⟩
    (.num 5 13 TR31.Binary.Leaf0781.groups TR31.Binary.Leaf0781.valid) (.num 4 13 TR31.Binary.Leaf0190.groups TR31.Binary.Leaf0190.valid)) .bc) (.num 4 15 TR31.Binary.Leaf0344.groups TR31.Binary.Leaf0344.valid))) .bc)) (.cut ⟨78,2,261,1,83,[4]⟩
    .bc (.cut ⟨0,19,328,0,51,[3]⟩
    (.cut ⟨26,0,0,0,7,[10]⟩
    (.cut ⟨0,23,51,5,0,[9]⟩
    (.cut ⟨19,0,3,0,0,[]⟩
    (.cut ⟨15,0,2,0,1,[]⟩
    (.num 5 13 TR31.Binary.Leaf0787.groups TR31.Binary.Leaf0787.valid) (.num 4 13 TR31.Binary.Leaf0205.groups TR31.Binary.Leaf0205.valid)) (.num 4 14 TR31.Binary.Leaf0276.groups TR31.Binary.Leaf0276.valid)) .bc) (.cut ⟨0,0,80,0,0,[]⟩
    (.num 4 15 TR31.Binary.Leaf0343.groups TR31.Binary.Leaf0343.valid) .bc)) .bc)))
    (.cut ⟨270,548,0,0,0,[]⟩
    (.cut ⟨74,505,0,10,0,[]⟩
    (.cut ⟨35,74,0,22,0,[]⟩
    (.num 3 17 TR31.Binary.Leaf0116.groups TR31.Binary.Leaf0116.valid) (.cut ⟨27,26,12,7,0,[11]⟩
    (.num 3 16 TR31.Binary.Leaf0093.groups TR31.Binary.Leaf0093.valid) (.cut ⟨27,6,5,3,0,[10]⟩
    (.num 3 15 TR31.Binary.Leaf0027.groups TR31.Binary.Leaf0027.valid) (.num 4 15 TR31.Binary.Leaf0473.groups TR31.Binary.Leaf0473.valid)))) (.cut ⟨74,242,0,109,23,[11]⟩
    .bc (.cut ⟨54,34,0,17,0,[10]⟩
    (.cut ⟨20,81,0,22,0,[]⟩
    .bc (.num 4 15 TR31.Binary.Leaf0510.groups TR31.Binary.Leaf0510.valid)) (.cut ⟨54,0,0,0,10,[9]⟩
    .bc (.cut ⟨34,17,0,8,0,[]⟩
    (.num 4 14 TR31.Binary.Leaf0305.groups TR31.Binary.Leaf0305.valid) (.cut ⟨19,0,20,0,0,[7]⟩
    (.num 4 13 TR31.Binary.Leaf0246.groups TR31.Binary.Leaf0246.valid) (.num 5 13 TR31.Binary.Leaf0832.groups TR31.Binary.Leaf0832.valid))))))) (.cut ⟨183,374,82,75,19,[]⟩
    (.cut ⟨87,55,0,0,0,[3]⟩
    .bc (.cut ⟨56,55,19,2,0,[]⟩
    (.cut ⟨21,56,0,0,0,[]⟩
    (.num 3 15 TR31.Binary.Leaf0037.groups TR31.Binary.Leaf0037.valid) (.num 4 15 TR31.Binary.Leaf0447.groups TR31.Binary.Leaf0447.valid)) (.cut ⟨56,0,0,0,25,[9]⟩
    .bc (.cut ⟨36,2,0,1,0,[]⟩
    (.num 4 14 TR31.Binary.Leaf0306.groups TR31.Binary.Leaf0306.valid) (.cut ⟨21,0,17,0,0,[7]⟩
    (.num 4 13 TR31.Binary.Leaf0227.groups TR31.Binary.Leaf0227.valid) (.num 5 13 TR31.Binary.Leaf0836.groups TR31.Binary.Leaf0836.valid)))))) .bc)) := by decide +kernel

theorem r_7_21_1174 (rules : Rules) : Goal 7 21 1174 :=
  fastProve rules plain (fun h => False.elim (h rfl)) test_r_7_21_1174

private theorem test_r_6_22_769 : fastRoot basic 6 22 769 540 209 10
    ⟨6,21,540,209,0,0,[([63,95,111,119,123,125,126,159,175,183,187,189,190,207,215,219,221,222,231,235,237,238,287,303,311,315,317,318,335,399,455,459,461,462,543,559,567,571,573,574,591,655,711,715,717,718,1055,1071,1079,1083,1085,1086,1103,1167,1223,1227,1229,1230,2079,2095,2103,2107,2109,2110,2127,2191,2247,2251,2253,2254,4127,4143,4151,4155,4157,4158,4175,4239,4295,4299,4301,4302,8223,8239,8247,8251,8253,8254,8271,8335,8391,8395,8397,8398,16415,16431,16439,16443,16445,16446,16463,16527,16583,16587,16589,16590,32799,32815,32823,32827,32829,32830,32847,32911,32967,32971,32973,32974,65567,65583,65591,65595,65597,65598,65615,65679,65735,65739,65741,65742,131103,131119,131127,131131,131133,131134,131151,131215,131271,131275,131277,131278,262175,262191,262199,262203,262205,262206,262223,262287,262343,262347,262349,262350,524319,524335,524343,524347,524349,524350,524367,524431,524487,524491,524493,524494,1048607,1048623,1048631,1048635,1048637,1048638,1048655,1048719,1048775,1048779,1048781,1048782],10)]⟩ ⟨16,21,209,540,0,0,[([2096945,2096946,2096948,2096952,2096977,2096993,2097008,2097041,2097057,2097072,2097089,2097090,2097092,2097096,2097104,2097120],10)]⟩
    (.cut ⟨152,41,0,0,0,[4]⟩
    (.cut ⟨107,96,0,29,0,[5]⟩
    (.cut ⟨85,104,0,41,0,[4]⟩
    (.cut ⟨63,105,0,35,0,[]⟩
    (.cut ⟨51,58,0,3,0,[]⟩
    (.cut ⟨30,91,0,24,0,[]⟩
    (.cut ⟨0,163,0,0,0,[]⟩
    (.cut ⟨26,1,0,0,0,[]⟩
    (.cut ⟨16,12,0,2,0,[]⟩
    (.num 6 12 TR31.Binary.Leaf0993.groups TR31.Binary.Leaf0993.valid) (.num 5 12 TR31.Binary.Leaf0560.groups TR31.Binary.Leaf0560.valid)) (.num 5 13 TR31.Binary.Leaf0691.groups TR31.Binary.Leaf0691.valid)) .bc) (.cut ⟨0,23,26,11,11,[3]⟩
    (.cut ⟨14,0,2,0,0,[7]⟩
    (.num 5 13 TR31.Binary.Leaf0800.groups TR31.Binary.Leaf0800.valid) (.num 4 13 TR31.Binary.Leaf0212.groups TR31.Binary.Leaf0212.valid)) .bc)) (.cut ⟨0,26,82,1,0,[3]⟩
    (.cut ⟨19,0,0,0,0,[]⟩
    (.cut ⟨15,0,0,0,0,[]⟩
    (.num 5 13 TR31.Binary.Leaf0793.groups TR31.Binary.Leaf0793.valid) (.num 4 13 TR31.Binary.Leaf0203.groups TR31.Binary.Leaf0203.valid)) (.num 4 14 TR31.Binary.Leaf0273.groups TR31.Binary.Leaf0273.valid)) .bc)) (.cut ⟨0,17,133,8,0,[3]⟩
    (.cut ⟨23,0,0,0,0,[]⟩
    (.cut ⟨0,69,0,0,0,[]⟩
    (.cut ⟨15,3,0,0,0,[]⟩
    (.num 5 13 TR31.Binary.Leaf0703.groups TR31.Binary.Leaf0703.valid) (.num 4 13 TR31.Binary.Leaf0199.groups TR31.Binary.Leaf0199.valid)) .bc) (.num 4 15 TR31.Binary.Leaf0379.groups TR31.Binary.Leaf0379.valid)) .bc)) (.cut ⟨0,16,196,8,0,[3]⟩
    (.cut ⟨30,0,0,0,0,[]⟩
    (.cut ⟨0,87,0,0,0,[]⟩
    (.cut ⟨20,0,0,0,0,[]⟩
    (.cut ⟨16,0,0,0,0,[]⟩
    (.num 5 13 TR31.Binary.Leaf0778.groups TR31.Binary.Leaf0778.valid) (.num 4 13 TR31.Binary.Leaf0190.groups TR31.Binary.Leaf0190.valid)) (.num 4 14 TR31.Binary.Leaf0270.groups TR31.Binary.Leaf0270.valid)) .bc) (.cut ⟨10,0,0,0,5,[]⟩
    (.num 4 15 TR31.Binary.Leaf0410.groups TR31.Binary.Leaf0410.valid) (.num 3 15 TR31.Binary.Leaf0001.groups TR31.Binary.Leaf0001.valid))) .bc)) (.cut ⟨28,0,0,0,26,[0,3]⟩
    (.cut ⟨0,42,229,4,0,[11]⟩
    (.cut ⟨30,0,5,0,10,[]⟩
    (.cut ⟨0,79,0,15,0,[9]⟩
    (.cut ⟨20,0,4,0,2,[]⟩
    (.cut ⟨0,34,1,17,0,[7]⟩
    (.num 5 13 TR31.Binary.Leaf0651.groups TR31.Binary.Leaf0651.valid) .bc) (.num 4 14 TR31.Binary.Leaf0268.groups TR31.Binary.Leaf0268.valid)) .bc) (.cut ⟨10,0,0,0,5,[]⟩
    (.num 4 15 TR31.Binary.Leaf0409.groups TR31.Binary.Leaf0409.valid) (.num 3 15 TR31.Binary.Leaf0001.groups TR31.Binary.Leaf0001.valid))) .bc) (.cut ⟨2,0,0,0,16,[0]⟩
    (.cut ⟨0,16,23,0,12,[11]⟩
    (.cut ⟨0,18,8,0,4,[10]⟩
    (.num 4 15 TR31.Binary.Leaf0339.groups TR31.Binary.Leaf0339.valid) .bc) .bc) (.num 3 17 TR31.Binary.Leaf0104.groups TR31.Binary.Leaf0104.valid)))) (.cut ⟨44,0,0,0,1,[4]⟩
    (.cut ⟨0,29,386,14,0,[4,12]⟩
    (.cut ⟨34,0,0,0,0,[]⟩
    (.cut ⟨0,100,0,0,0,[]⟩
    (.cut ⟨23,0,0,0,0,[]⟩
    (.cut ⟨20,0,0,0,0,[]⟩
    (.cut ⟨0,43,0,10,0,[]⟩
    (.num 5 13 TR31.Binary.Leaf0642.groups TR31.Binary.Leaf0642.valid) .bc) (.num 4 14 TR31.Binary.Leaf0266.groups TR31.Binary.Leaf0266.valid)) (.num 4 15 TR31.Binary.Leaf0381.groups TR31.Binary.Leaf0381.valid)) .bc) (.cut ⟨0,0,74,0,0,[]⟩
    (.cut ⟨8,0,0,0,0,[]⟩
    (.num 4 15 TR31.Binary.Leaf0332.groups TR31.Binary.Leaf0332.valid) (.num 3 15 TR31.Binary.Leaf0021.groups TR31.Binary.Leaf0021.valid)) .bc)) .bc) (.cut ⟨4,0,0,0,3,[0]⟩
    (.cut ⟨0,7,90,0,6,[12]⟩
    (.cut ⟨10,0,1,0,0,[11]⟩
    (.cut ⟨0,17,7,0,0,[]⟩
    (.num 4 15 TR31.Binary.Leaf0322.groups TR31.Binary.Leaf0322.valid) .bc) (.num 3 16 TR31.Binary.Leaf0063.groups TR31.Binary.Leaf0063.valid)) .bc) (.num 3 18 TR31.Binary.Leaf0127.groups TR31.Binary.Leaf0127.valid))))
    (.cut ⟨147,540,0,6,0,[4]⟩
    (.cut ⟨47,147,0,4,0,[0]⟩
    (.num 3 19 TR31.Binary.Leaf0161.groups TR31.Binary.Leaf0161.valid) (.cut ⟨47,44,3,22,0,[3,13]⟩
    (.num 3 18 TR31.Binary.Leaf0135.groups TR31.Binary.Leaf0135.valid) (.cut ⟨37,4,3,1,0,[3,12]⟩
    (.num 3 17 TR31.Binary.Leaf0124.groups TR31.Binary.Leaf0124.valid) (.cut ⟨27,16,13,3,0,[11]⟩
    (.num 3 16 TR31.Binary.Leaf0087.groups TR31.Binary.Leaf0087.valid) (.cut ⟨27,11,0,5,0,[10]⟩
    .bc (.num 4 15 TR31.Binary.Leaf0488.groups TR31.Binary.Leaf0488.valid)))))) (.cut ⟨99,525,49,93,6,[0,13]⟩
    (.cut ⟨48,27,0,2,0,[4,2]⟩
    .bc (.cut ⟨37,15,6,3,0,[3,12]⟩
    (.num 3 17 TR31.Binary.Leaf0123.groups TR31.Binary.Leaf0123.valid) (.cut ⟨27,6,17,3,0,[11]⟩
    (.num 3 16 TR31.Binary.Leaf0086.groups TR31.Binary.Leaf0086.valid) (.cut ⟨27,1,10,0,0,[10]⟩
    .bc (.num 4 15 TR31.Binary.Leaf0445.groups TR31.Binary.Leaf0445.valid))))) (.cut ⟨99,172,20,57,38,[3,12]⟩
    .bc (.cut ⟨67,151,20,44,0,[11]⟩
    (.cut ⟨32,20,0,1,0,[]⟩
    .bc (.cut ⟨23,12,0,2,0,[10]⟩
    (.num 3 15 TR31.Binary.Leaf0045.groups TR31.Binary.Leaf0045.valid) (.num 4 15 TR31.Binary.Leaf0465.groups TR31.Binary.Leaf0465.valid))) (.cut ⟨67,14,0,7,0,[10]⟩
    .bc (.cut ⟨43,44,0,22,0,[9]⟩
    (.num 4 15 TR31.Binary.Leaf0507.groups TR31.Binary.Leaf0507.valid) (.cut ⟨25,7,24,3,0,[8]⟩
    (.num 4 14 TR31.Binary.Leaf0313.groups TR31.Binary.Leaf0313.valid) (.cut ⟨25,11,0,5,3,[7]⟩
    .bc (.num 5 13 TR31.Binary.Leaf0913.groups TR31.Binary.Leaf0913.valid))))))))) := by decide +kernel

theorem r_6_22_769 (rules : Rules) : Goal 6 22 769 :=
  fastProve rules plain (fun h => False.elim (h rfl)) test_r_6_22_769

private theorem test_r_6_24_1235 : fastRoot basic 6 24 1235 897 308 15
    ⟨6,23,897,308,0,0,[([63,95,111,119,123,125,126,159,175,183,187,189,190,207,215,219,221,222,231,235,237,238,287,303,311,315,317,318,335,399,455,459,461,462,543,559,567,571,573,574,591,655,711,715,717,718,1055,1071,1079,1083,1085,1086,1103,1167,1223,1227,1229,1230,2079,2095,2103,2107,2109,2110,2127,2191,2247,2251,2253,2254,4127,4143,4151,4155,4157,4158,4175,4239,4295,4299,4301,4302,8223,8239,8247,8251,8253,8254,8271,8335,8391,8395,8397,8398,16415,16431,16439,16443,16445,16446,16463,16527,16583,16587,16589,16590,32799,32815,32823,32827,32829,32830,32847,32911,32967,32971,32973,32974,65567,65583,65591,65595,65597,65598,65615,65679,65735,65739,65741,65742,131103,131119,131127,131131,131133,131134,131151,131215,131271,131275,131277,131278,262175,262191,262199,262203,262205,262206,262223,262287,262343,262347,262349,262350,524319,524335,524343,524347,524349,524350,524367,524431,524487,524491,524493,524494,1048607,1048623,1048631,1048635,1048637,1048638,1048655,1048719,1048775,1048779,1048781,1048782,2097183,2097199,2097207,2097211,2097213,2097214,2097231,2097295,2097351,2097355,2097357,2097358,4194335,4194351,4194359,4194363,4194365,4194366,4194383,4194447,4194503,4194507,4194509,4194510],14),([231,235,237,238,287,303,311,315,317,318,335,399,455,459,461,462,543,559,567,571,573,574,591,655,711,715,717,718,1055,1071,1079,1083,1085,1086,1103,1167,1223,1227,1229,1230,2079,2095,2103,2107,2109,2110,2127,2191,2247,2251,2253,2254,4127,4143,4151,4155,4157,4158,4175,4239,4295,4299,4301,4302,8223,8239,8247,8251,8253,8254,8271,8335,8391,8395,8397,8398,16415,16431,16439,16443,16445,16446,16463,16527,16583,16587,16589,16590,32799,32815,32823,32827,32829,32830,32847,32911,32967,32971,32973,32974,65567,65583,65591,65595,65597,65598,65615,65679,65735,65739,65741,65742,131103,131119,131127,131131,131133,131134,131151,131215,131271,131275,131277,131278,262175,262191,262199,262203,262205,262206,262223,262287,262343,262347,262349,262350,524319,524335,524343,524347,524349,524350,524367,524431,524487,524491,524493,524494,1048607,1048623,1048631,1048635,1048637,1048638,1048655,1048719,1048775,1048779,1048781,1048782,2097183,2097199,2097207,2097211,2097213,2097214,2097231,2097295,2097351,2097355,2097357,2097358,4194335,4194351,4194359,4194363,4194365,4194366,4194383,4194447,4194503,4194507,4194509,4194510],1)]⟩ ⟨18,23,308,897,0,0,[([8388401,8388402,8388404,8388408,8388433,8388449,8388464,8388497,8388513,8388528,8388545,8388546,8388548,8388552,8388560,8388576],14),([8388402,8388404,8388408,8388433,8388449,8388464,8388497,8388513,8388528,8388545,8388546,8388548,8388552,8388560,8388576],1)]⟩
    (.cut ⟨229,59,0,18,0,[4,5]⟩
    (.cut ⟨146,238,0,119,0,[5,5]⟩
    (.cut ⟨140,130,0,3,0,[4,4]⟩
    (.cut ⟨94,203,0,101,0,[]⟩
    (.cut ⟨93,62,0,0,0,[]⟩
    (.cut ⟨62,109,0,33,0,[]⟩
    (.cut ⟨45,95,0,23,0,[]⟩
    (.cut ⟨0,220,0,0,0,[]⟩
    (.cut ⟨36,2,0,1,0,[]⟩
    (.cut ⟨26,2,0,1,0,[]⟩
    (.cut ⟨16,12,0,2,0,[]⟩
    (.num 6 12 TR31.Binary.Leaf0993.groups TR31.Binary.Leaf0993.valid) (.num 5 12 TR31.Binary.Leaf0560.groups TR31.Binary.Leaf0560.valid)) (.num 5 13 TR31.Binary.Leaf0678.groups TR31.Binary.Leaf0678.valid)) (.cut ⟨16,0,0,0,7,[3]⟩
    (.num 5 13 TR31.Binary.Leaf0766.groups TR31.Binary.Leaf0766.valid) (.num 4 13 TR31.Binary.Leaf0185.groups TR31.Binary.Leaf0185.valid))) .bc) (.cut ⟨0,24,88,12,0,[3]⟩
    (.cut ⟨20,0,0,0,0,[]⟩
    (.cut ⟨0,52,0,8,0,[]⟩
    (.num 5 13 TR31.Binary.Leaf0701.groups TR31.Binary.Leaf0701.valid) .bc) (.num 4 14 TR31.Binary.Leaf0261.groups TR31.Binary.Leaf0261.valid)) .bc)) (.cut ⟨0,21,133,10,0,[3]⟩
    (.cut ⟨25,0,0,0,0,[]⟩
    (.cut ⟨0,67,0,13,0,[]⟩
    (.cut ⟨16,0,0,0,0,[]⟩
    (.num 5 13 TR31.Binary.Leaf0751.groups TR31.Binary.Leaf0751.valid) (.num 4 13 TR31.Binary.Leaf0192.groups TR31.Binary.Leaf0192.valid)) .bc) (.num 4 15 TR31.Binary.Leaf0356.groups TR31.Binary.Leaf0356.valid)) .bc)) (.cut ⟨0,62,195,0,0,[]⟩
    (.cut ⟨27,0,0,0,0,[]⟩
    (.cut ⟨25,0,0,0,0,[]⟩
    (.cut ⟨0,52,0,26,0,[]⟩
    (.cut ⟨15,0,0,0,0,[]⟩
    (.num 5 13 TR31.Binary.Leaf0680.groups TR31.Binary.Leaf0680.valid) (.num 4 13 TR31.Binary.Leaf0207.groups TR31.Binary.Leaf0207.valid)) .bc) (.num 4 15 TR31.Binary.Leaf0358.groups TR31.Binary.Leaf0358.valid)) (.cut ⟨0,0,66,0,0,[]⟩
    (.num 4 15 TR31.Binary.Leaf0318.groups TR31.Binary.Leaf0318.valid) .bc)) .bc)) (.cut ⟨0,0,144,0,72,[3]⟩
    (.cut ⟨0,102,0,22,0,[11]⟩
    (.cut ⟨30,0,0,0,23,[]⟩
    (.cut ⟨22,0,0,0,13,[9]⟩
    (.cut ⟨18,2,0,1,0,[8]⟩
    (.cut ⟨0,48,18,0,4,[]⟩
    (.num 5 13 TR31.Binary.Leaf0718.groups TR31.Binary.Leaf0718.valid) (.num 4 13 TR31.Binary.Leaf0222.groups TR31.Binary.Leaf0222.valid)) (.num 4 14 TR31.Binary.Leaf0279.groups TR31.Binary.Leaf0279.valid)) (.num 4 15 TR31.Binary.Leaf0392.groups TR31.Binary.Leaf0392.valid)) (.cut ⟨10,0,0,0,0,[]⟩
    (.num 4 15 TR31.Binary.Leaf0415.groups TR31.Binary.Leaf0415.valid) (.num 3 15 TR31.Binary.Leaf0001.groups TR31.Binary.Leaf0001.valid))) .bc) .bc)) (.cut ⟨4,138,76,0,153,[5,3]⟩
    (.cut ⟨30,3,0,0,0,[5,12]⟩
    (.cut ⟨37,0,0,0,39,[5]⟩
    (.cut ⟨0,71,37,13,19,[5,10]⟩
    (.cut ⟨23,0,0,0,0,[5,9]⟩
    (.cut ⟨20,0,0,0,11,[5]⟩
    (.cut ⟨0,31,36,0,0,[5,7]⟩
    (.num 5 13 TR31.Binary.Leaf0686.groups TR31.Binary.Leaf0686.valid) .bc) (.num 4 14 TR31.Binary.Leaf0262.groups TR31.Binary.Leaf0262.valid)) (.num 4 15 TR31.Binary.Leaf0385.groups TR31.Binary.Leaf0385.valid)) .bc) (.cut ⟨11,0,0,0,0,[]⟩
    (.cut ⟨0,1,69,0,0,[]⟩
    (.num 4 15 TR31.Binary.Leaf0334.groups TR31.Binary.Leaf0334.valid) .bc) (.num 3 16 TR31.Binary.Leaf0051.groups TR31.Binary.Leaf0051.valid))) (.cut ⟨0,0,129,0,38,[]⟩
    (.cut ⟨0,1,54,0,0,[11]⟩
    (.cut ⟨10,0,0,0,3,[]⟩
    (.num 4 15 TR31.Binary.Leaf0403.groups TR31.Binary.Leaf0403.valid) (.num 3 15 TR31.Binary.Leaf0001.groups TR31.Binary.Leaf0001.valid)) .bc) .bc)) .bc)) (.cut ⟨15,0,0,0,222,[0,0,3]⟩
    (.cut ⟨4,74,78,17,0,[5,13]⟩
    (.cut ⟨45,0,0,0,0,[5]⟩
    (.cut ⟨0,55,222,27,0,[5]⟩
    (.cut ⟨30,0,0,0,0,[5]⟩
    (.cut ⟨0,85,0,14,0,[5]⟩
    (.cut ⟨20,0,0,0,0,[5]⟩
    (.cut ⟨16,0,0,0,0,[5]⟩
    (.num 5 13 TR31.Binary.Leaf0802.groups TR31.Binary.Leaf0802.valid) (.num 4 13 TR31.Binary.Leaf0187.groups TR31.Binary.Leaf0187.valid)) (.num 4 14 TR31.Binary.Leaf0267.groups TR31.Binary.Leaf0267.valid)) .bc) (.cut ⟨10,0,0,0,5,[]⟩
    (.num 4 15 TR31.Binary.Leaf0408.groups TR31.Binary.Leaf0408.valid) (.num 3 15 TR31.Binary.Leaf0001.groups TR31.Binary.Leaf0001.valid))) .bc) (.cut ⟨12,0,0,0,13,[]⟩
    (.cut ⟨0,6,56,0,0,[11]⟩
    (.cut ⟨9,0,5,0,0,[]⟩
    (.num 4 15 TR31.Binary.Leaf0366.groups TR31.Binary.Leaf0366.valid) (.num 3 15 TR31.Binary.Leaf0017.groups TR31.Binary.Leaf0017.valid)) .bc) (.num 3 17 TR31.Binary.Leaf0098.groups TR31.Binary.Leaf0098.valid))) .bc) (.cut ⟨1,0,0,0,14,[0,0]⟩
    (.cut ⟨0,21,51,0,26,[4,13]⟩
    (.cut ⟨0,24,7,0,3,[4,12]⟩
    (.cut ⟨0,23,13,0,7,[4,11]⟩
    (.cut ⟨0,22,1,0,1,[4,10]⟩
    (.num 4 15 TR31.Binary.Leaf0424.groups TR31.Binary.Leaf0424.valid) .bc) .bc) .bc) .bc) (.num 3 19 TR31.Binary.Leaf0153.groups TR31.Binary.Leaf0153.valid)))) (.cut ⟨5,11,534,5,46,[4,4,3]⟩
    (.cut ⟨56,0,0,0,21,[4,4,14]⟩
    (.cut ⟨50,0,0,0,23,[5,13]⟩
    (.cut ⟨0,145,10,26,5,[5,12]⟩
    (.cut ⟨36,0,0,0,12,[5,11]⟩
    (.cut ⟨29,0,2,0,1,[5,10]⟩
    (.cut ⟨0,75,6,37,0,[5,9]⟩
    (.cut ⟨20,0,3,0,0,[5]⟩
    (.cut ⟨16,0,2,0,1,[5]⟩
    (.num 5 13 TR31.Binary.Leaf0796.groups TR31.Binary.Leaf0796.valid) (.num 4 13 TR31.Binary.Leaf0190.groups TR31.Binary.Leaf0190.valid)) (.num 4 14 TR31.Binary.Leaf0271.groups TR31.Binary.Leaf0271.valid)) .bc) (.cut ⟨10,0,0,0,9,[]⟩
    (.num 4 15 TR31.Binary.Leaf0421.groups TR31.Binary.Leaf0421.valid) (.num 3 15 TR31.Binary.Leaf0000.groups TR31.Binary.Leaf0000.valid))) (.cut ⟨11,0,0,0,11,[]⟩
    (.cut ⟨0,1,65,0,0,[10]⟩
    (.num 4 15 TR31.Binary.Leaf0350.groups TR31.Binary.Leaf0350.valid) .bc) (.num 3 16 TR31.Binary.Leaf0050.groups TR31.Binary.Leaf0050.valid))) .bc) (.cut ⟨0,0,139,0,0,[]⟩
    (.cut ⟨12,0,0,0,0,[]⟩
    (.cut ⟨11,0,0,0,0,[]⟩
    (.cut ⟨0,11,0,0,0,[]⟩
    (.num 4 15 TR31.Binary.Leaf0328.groups TR31.Binary.Leaf0328.valid) .bc) (.num 3 16 TR31.Binary.Leaf0052.groups TR31.Binary.Leaf0052.valid)) (.num 3 17 TR31.Binary.Leaf0100.groups TR31.Binary.Leaf0100.valid)) .bc)) (.cut ⟨0,0,182,0,1,[0]⟩
    (.cut ⟨14,0,0,0,0,[13]⟩
    (.cut ⟨0,7,45,0,0,[]⟩
    (.cut ⟨10,2,0,1,0,[]⟩
    (.cut ⟨9,0,0,0,0,[]⟩
    (.num 4 15 TR31.Binary.Leaf0374.groups TR31.Binary.Leaf0374.valid) (.num 3 15 TR31.Binary.Leaf0011.groups TR31.Binary.Leaf0011.valid)) (.num 3 16 TR31.Binary.Leaf0055.groups TR31.Binary.Leaf0055.valid)) .bc) (.num 3 18 TR31.Binary.Leaf0128.groups TR31.Binary.Leaf0128.valid)) .bc)) .bc))
    (.cut ⟨227,894,0,147,0,[4,4]⟩
    (.cut ⟨81,0,0,0,0,[0]⟩
    .bc (.cut ⟨66,0,0,0,0,[3]⟩
    (.num 3 20 TR31.Binary.Leaf0172.groups TR31.Binary.Leaf0172.valid) (.cut ⟨51,0,15,0,0,[3]⟩
    (.num 3 19 TR31.Binary.Leaf0158.groups TR31.Binary.Leaf0158.valid) (.cut ⟨51,0,0,0,0,[]⟩
    .bc (.cut ⟨39,0,0,0,0,[]⟩
    (.num 3 17 TR31.Binary.Leaf0119.groups TR31.Binary.Leaf0119.valid) (.cut ⟨29,0,12,0,0,[]⟩
    (.num 3 16 TR31.Binary.Leaf0083.groups TR31.Binary.Leaf0083.valid) (.cut ⟨29,0,0,0,0,[]⟩
    .bc (.num 4 15 TR31.Binary.Leaf0482.groups TR31.Binary.Leaf0482.valid)))))))) (.cut ⟨175,477,81,4,0,[0,4,15]⟩
    (.cut ⟨52,240,0,39,0,[4,0]⟩
    .bc (.cut ⟨52,81,0,0,0,[3,14]⟩
    .bc (.cut ⟨38,120,0,20,0,[]⟩
    (.num 3 18 TR31.Binary.Leaf0137.groups TR31.Binary.Leaf0137.valid) (.cut ⟨38,40,0,20,0,[12]⟩
    .bc (.cut ⟨29,20,0,4,0,[11]⟩
    (.num 3 16 TR31.Binary.Leaf0091.groups TR31.Binary.Leaf0091.valid) (.cut ⟨29,0,0,0,0,[10]⟩
    .bc (.num 4 15 TR31.Binary.Leaf0485.groups TR31.Binary.Leaf0485.valid))))))) (.cut ⟨164,308,44,79,44,[1,3,14]⟩
    .bc (.cut ⟨118,154,55,30,0,[13]⟩
    (.cut ⟨46,43,0,0,0,[]⟩
    .bc (.cut ⟨34,43,0,21,0,[]⟩
    (.num 3 17 TR31.Binary.Leaf0115.groups TR31.Binary.Leaf0115.valid) (.cut ⟨34,0,0,0,0,[11]⟩
    .bc (.cut ⟨25,21,0,10,0,[]⟩
    (.num 3 15 TR31.Binary.Leaf0041.groups TR31.Binary.Leaf0041.valid) (.num 4 15 TR31.Binary.Leaf0462.groups TR31.Binary.Leaf0462.valid))))) (.cut ⟨118,86,0,43,40,[12]⟩
    .bc (.cut ⟨86,30,0,4,0,[11]⟩
    (.cut ⟨32,31,0,1,0,[]⟩
    .bc (.cut ⟨23,29,0,2,0,[10]⟩
    (.num 3 15 TR31.Binary.Leaf0040.groups TR31.Binary.Leaf0040.valid) (.num 4 15 TR31.Binary.Leaf0466.groups TR31.Binary.Leaf0466.valid))) (.cut ⟨56,65,32,0,0,[10]⟩
    (.cut ⟨20,60,0,5,0,[]⟩
    (.num 3 15 TR31.Binary.Leaf0036.groups TR31.Binary.Leaf0036.valid) (.num 4 15 TR31.Binary.Leaf0452.groups TR31.Binary.Leaf0452.valid)) (.cut ⟨56,14,0,7,0,[]⟩
    .bc (.cut ⟨37,0,0,0,0,[8]⟩
    (.num 4 14 TR31.Binary.Leaf0311.groups TR31.Binary.Leaf0311.valid) (.cut ⟨22,3,19,0,0,[]⟩
    (.num 4 13 TR31.Binary.Leaf0245.groups TR31.Binary.Leaf0245.valid) (.num 5 13 TR31.Binary.Leaf0833.groups TR31.Binary.Leaf0833.valid))))))))))) := by decide +kernel

theorem r_6_24_1235 (rules : Rules) : Goal 6 24 1235 :=
  fastProve rules plain (fun h => False.elim (h rfl)) test_r_6_24_1235

end TR31.Forest.High
