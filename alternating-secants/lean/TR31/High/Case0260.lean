module
public import TR31.Binary.Leaves0000
public import TR31.Binary.Leaves0010
public import TR31.Binary.Leaves0020
public import TR31.Binary.Leaves0030
public import TR31.Binary.Leaves0040
public import TR31.Binary.Leaves0060
public import TR31.Binary.Leaves0070
public import TR31.Binary.Leaves0080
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
public import TR31.Binary.Leaves0220
public import TR31.Binary.Leaves0240
public import TR31.Binary.Leaves0250
public import TR31.Binary.Leaves0260
public import TR31.Binary.Leaves0280
public import TR31.Binary.Leaves0290
public import TR31.Binary.Leaves0300
public import TR31.Binary.Leaves0340
public import TR31.Binary.Leaves0350
public import TR31.Binary.Leaves0360
public import TR31.Binary.Leaves0410
public import TR31.Binary.Leaves0420
public import TR31.Binary.Leaves0430
public import TR31.Binary.Leaves0480
public import TR31.Binary.Leaves0490
public import TR31.Binary.Leaves0510
public import TR31.Binary.Leaves0650
public import TR31.Binary.Leaves0690
public import TR31.Binary.Leaves0740
public import TR31.Binary.Leaves0770
public import TR31.Binary.Leaves0790
public import TR31.Binary.Leaves0800
public import TR31.Binary.Leaves0810
public import TR31.Binary.Leaves0840
public import TR31.Binary.Leaves0850
public import TR31.Binary.Leaves0880
public import TR31.Forest
public import TR31.ForestFast

/- Emitted by code/orbit/forest.py. -/
@[expose] public section
namespace TR31.Forest.High
set_option maxRecDepth 85000
set_option maxHeartbeats 150000000
set_option Elab.async false

private theorem test_r_10_20_1829 : fastRoot basic 10 20 1829 901 914 7
    ⟨10,19,901,914,0,0,[([1023,1535,1791,1919,1983,2015,2031,2039,2043,2045,2046,2559,2815,2943,3007,3039,3055,3063,3067,3069,3070,3327,3455,3519,3551,3567,3575,3579,3581,3582,3711,3775,3807,3823,3831,3835,3837,3838,4607,4863,4991,5055,5087,5103,5111,5115,5117,5118,5375,6399,7295,7359,7391,7407,7415,7419,7421,7422,8703,8959,9087,9151,9183,9199,9207,9211,9213,9214,9471,10495,11391,11455,11487,11503,11511,11515,11517,11518,16895,17151,17279,17343,17375,17391,17399,17403,17405,17406,17663,18687,19583,19647,19679,19695,19703,19707,19709,19710,33279,33535,33663,33727,33759,33775,33783,33787,33789,33790,34047,35071,35967,36031,36063,36079,36087,36091,36093,36094,66047,66303,66431,66495,66527,66543,66551,66555,66557,66558,66815,67839,68735,68799,68831,68847,68855,68859,68861,68862,131583,131839,131967,132031,132063,132079,132087,132091,132093,132094,132351,133375,134271,134335,134367,134383,134391,134395,134397,134398,262655,262911,263039,263103,263135,263151,263159,263163,263165,263166,263423,264447,265343,265407,265439,265455,265463,265467,265469,265470],7)]⟩ ⟨10,19,914,901,0,0,[([520961,520962,520964,520968,520976,520992,521024,521088,521473,521729,521984,522497,522753,523008,523265,523266,523268,523272,523280,523296,523328,523392,523520,523776],7)]⟩
    (.cut ⟨493,302,0,149,0,[8]⟩
    (.cut ⟨235,549,0,274,0,[8]⟩
    (.cut ⟨113,395,0,197,0,[10]⟩
    (.cut ⟨37,318,0,105,0,[10]⟩
    (.cut ⟨7,228,0,23,0,[10]⟩
    (.num 4 14 TR31.Binary.Leaf0297.groups TR31.Binary.Leaf0297.valid) (.cut ⟨0,153,11,34,6,[7]⟩
    (.num 4 13 TR31.Binary.Leaf0218.groups TR31.Binary.Leaf0218.valid) .bc)) .bc) .bc) .bc) (.cut ⟨235,0,273,0,64,[8,7]⟩
    .bc (.cut ⟨105,0,352,0,89,[0]⟩
    .bc (.cut ⟨48,0,210,0,111,[0]⟩
    .bc (.cut ⟨27,0,52,0,0,[0]⟩
    (.cut ⟨21,34,0,17,67,[]⟩
    .bc (.num 5 13 TR31.Binary.Leaf0747.groups TR31.Binary.Leaf0747.valid)) (.cut ⟨10,0,0,0,1,[0]⟩
    (.num 5 13 TR31.Binary.Leaf0799.groups TR31.Binary.Leaf0799.valid) (.num 4 13 TR31.Binary.Leaf0184.groups TR31.Binary.Leaf0184.valid)))))))
    (.cut ⟨512,184,0,58,0,[8]⟩
    (.cut ⟨229,614,0,299,0,[0]⟩
    (.cut ⟨110,425,0,212,0,[]⟩
    .bc .bc) .bc) .bc) := by decide +kernel

theorem r_10_20_1829 (rules : Rules) : Goal 10 20 1829 :=
  fastProve rules plain (fun h => False.elim (h rfl)) test_r_10_20_1829

private theorem test_r_6_30_4095 : fastRoot basic 6 30 4095 3276 819 0
    ⟨6,29,3276,819,0,0,[]⟩ ⟨24,29,819,3276,0,0,[]⟩
    (.cut ⟨674,162,0,61,0,[]⟩
    (.cut ⟨471,666,0,333,0,[]⟩
    (.cut ⟨402,568,0,270,0,[]⟩
    (.cut ⟨340,485,0,242,0,[]⟩
    (.cut ⟨285,412,0,206,0,[]⟩
    (.cut ⟨262,230,0,83,0,[]⟩
    (.cut ⟨181,364,0,182,0,[]⟩
    (.cut ⟨172,184,0,92,0,[]⟩
    (.cut ⟨117,265,0,132,0,[]⟩
    .bc (.cut ⟨4,0,124,0,62,[3]⟩
    (.cut ⟨0,116,62,41,31,[12]⟩
    (.cut ⟨34,0,0,0,7,[11]⟩
    (.cut ⟨30,0,0,0,15,[10]⟩
    (.cut ⟨0,66,28,23,14,[9]⟩
    (.cut ⟨18,0,3,0,4,[8]⟩
    (.cut ⟨15,0,0,0,3,[7]⟩
    (.num 5 13 TR31.Binary.Leaf0801.groups TR31.Binary.Leaf0801.valid) (.num 4 13 TR31.Binary.Leaf0205.groups TR31.Binary.Leaf0205.valid)) (.num 4 14 TR31.Binary.Leaf0285.groups TR31.Binary.Leaf0285.valid)) .bc) (.cut ⟨10,0,0,0,5,[]⟩
    (.num 4 15 TR31.Binary.Leaf0411.groups TR31.Binary.Leaf0411.valid) (.num 3 15 TR31.Binary.Leaf0001.groups TR31.Binary.Leaf0001.valid))) (.cut ⟨0,0,99,0,0,[]⟩
    (.cut ⟨9,0,5,0,2,[]⟩
    (.num 4 15 TR31.Binary.Leaf0351.groups TR31.Binary.Leaf0351.valid) (.num 3 15 TR31.Binary.Leaf0018.groups TR31.Binary.Leaf0018.valid)) .bc)) .bc) .bc)) .bc) .bc) .bc) .bc) .bc) .bc) .bc) .bc)
    (.cut ⟨708,2184,0,708,0,[]⟩
    .bc .bc) := by decide +kernel

theorem r_6_30_4095 (rules : Rules) : Goal 6 30 4095 :=
  fastProve rules plain (fun h => False.elim (h rfl)) test_r_6_30_4095

private theorem test_r_9_20_1679 : fastRoot basic 9 20 1679 918 755 3
    ⟨9,19,918,755,0,0,[([511,767,895,959,991,1007,1015,1019,1021,1022,1279,1407,1471,1503,1519,1527,1531,1533,1534,1663,1727,1759,1775,1783,1787,1789,1790,1855,1887,1903,1911,1915,1917,1918,2303,2431,2495,2527,2543,2551,2555,2557,2558,2687,3199,3647,3679,3695,3703,3707,3709,3710,4351,4479,4543,4575,4591,4599,4603,4605,4606,4735,5247,5695,5727,5743,5751,5755,5757,5758,8447,8575,8639,8671,8687,8695,8699,8701,8702,8831,9343,9791,9823,9839,9847,9851,9853,9854,16639,16767,16831,16863,16879,16887,16891,16893,16894,17023,17535,17983,18015,18031,18039,18043,18045,18046,33023,33151,33215,33247,33263,33271,33275,33277,33278,33407,33919,34367,34399,34415,34423,34427,34429,34430,65791,65919,65983,66015,66031,66039,66043,66045,66046,66175,66687,67135,67167,67183,67191,67195,67197,67198,131327,131455,131519,131551,131567,131575,131579,131581,131582,131711,132223,132671,132703,132719,132727,132731,132733,132734,262399,262527,262591,262623,262639,262647,262651,262653,262654,262783,263295,263743,263775,263791,263799,263803,263805,263806],3)]⟩ ⟨11,19,755,918,0,0,[([522625,522626,522628,522632,522640,522656,522688,522881,523009,523136,523393,523521,523648,523777,523778,523780,523784,523792,523808,523840,523904,524032],3)]⟩
    (.cut ⟨445,252,0,84,0,[7]⟩
    (.cut ⟨256,314,0,156,0,[7]⟩
    (.cut ⟨118,443,0,221,0,[9]⟩
    (.cut ⟨57,282,0,0,0,[9]⟩
    (.cut ⟨19,226,0,8,0,[9]⟩
    (.cut ⟨8,133,0,7,0,[9]⟩
    (.num 4 13 TR31.Binary.Leaf0229.groups TR31.Binary.Leaf0229.valid) (.num 5 13 TR31.Binary.Leaf0846.groups TR31.Binary.Leaf0846.valid)) (.cut ⟨0,179,13,37,6,[6]⟩
    (.num 5 13 TR31.Binary.Leaf0814.groups TR31.Binary.Leaf0814.valid) .bc)) .bc) .bc) .bc) (.cut ⟨186,16,312,8,77,[7,6]⟩
    .bc (.cut ⟨70,30,285,15,139,[0,5]⟩
    .bc (.cut ⟨34,8,82,0,155,[0,4]⟩
    .bc (.cut ⟨19,0,0,0,1,[0]⟩
    (.cut ⟨15,0,0,0,54,[7]⟩
    .bc (.num 4 13 TR31.Binary.Leaf0202.groups TR31.Binary.Leaf0202.valid)) (.num 4 14 TR31.Binary.Leaf0251.groups TR31.Binary.Leaf0251.valid))))))
    (.cut ⟨459,306,0,138,0,[7]⟩
    (.cut ⟨192,539,0,181,0,[0]⟩
    (.cut ⟨65,470,0,140,0,[]⟩
    (.cut ⟨39,104,0,2,0,[]⟩
    .bc (.cut ⟨39,0,0,0,0,[8]⟩
    .bc (.cut ⟨23,1,0,0,0,[]⟩
    (.num 4 13 TR31.Binary.Leaf0240.groups TR31.Binary.Leaf0240.valid) (.num 5 13 TR31.Binary.Leaf0855.groups TR31.Binary.Leaf0855.valid)))) .bc) .bc) .bc) := by decide +kernel

theorem r_9_20_1679 (rules : Rules) : Goal 9 20 1679 :=
  fastProve rules plain (fun h => False.elim (h rfl)) test_r_9_20_1679

private theorem test_r_6_27_2330 : fastRoot basic 6 27 2330 1813 517 0
    ⟨6,26,1813,517,0,0,[]⟩ ⟨21,26,517,1813,0,0,[]⟩
    (.cut ⟨418,103,0,35,0,[]⟩
    (.cut ⟨313,277,0,131,0,[]⟩
    (.cut ⟨219,436,0,216,0,[]⟩
    (.cut ⟨221,171,0,82,0,[]⟩
    (.cut ⟨162,235,0,114,0,[]⟩
    (.cut ⟨128,209,0,99,0,[]⟩
    (.cut ⟨80,273,0,136,0,[]⟩
    (.cut ⟨61,177,0,67,0,[]⟩
    (.cut ⟨75,47,0,23,0,[]⟩
    (.cut ⟨55,51,0,25,0,[]⟩
    (.cut ⟨0,226,0,110,0,[]⟩
    (.cut ⟨36,0,0,0,0,[]⟩
    (.cut ⟨26,0,0,0,0,[]⟩
    (.cut ⟨19,0,0,0,0,[]⟩
    .bc (.num 5 12 TR31.Binary.Leaf0516.groups TR31.Binary.Leaf0516.valid)) (.num 5 13 TR31.Binary.Leaf0694.groups TR31.Binary.Leaf0694.valid)) (.cut ⟨16,0,0,0,0,[]⟩
    (.num 5 13 TR31.Binary.Leaf0776.groups TR31.Binary.Leaf0776.valid) (.num 4 13 TR31.Binary.Leaf0191.groups TR31.Binary.Leaf0191.valid))) .bc) (.cut ⟨19,0,0,0,29,[3]⟩
    (.cut ⟨0,45,11,22,0,[8]⟩
    (.cut ⟨16,0,0,0,0,[]⟩
    (.num 5 13 TR31.Binary.Leaf0774.groups TR31.Binary.Leaf0774.valid) (.num 4 13 TR31.Binary.Leaf0191.groups TR31.Binary.Leaf0191.valid)) .bc) (.num 4 15 TR31.Binary.Leaf0420.groups TR31.Binary.Leaf0420.valid))) (.cut ⟨26,0,0,0,1,[3]⟩
    (.cut ⟨0,25,134,12,0,[9]⟩
    (.cut ⟨20,0,0,0,0,[]⟩
    (.cut ⟨0,45,0,0,0,[]⟩
    (.num 5 13 TR31.Binary.Leaf0650.groups TR31.Binary.Leaf0650.valid) .bc) (.num 4 14 TR31.Binary.Leaf0264.groups TR31.Binary.Leaf0264.valid)) .bc) (.cut ⟨0,23,9,0,16,[]⟩
    (.num 4 15 TR31.Binary.Leaf0341.groups TR31.Binary.Leaf0341.valid) (.num 3 15 TR31.Binary.Leaf0026.groups TR31.Binary.Leaf0026.valid)))) .bc) .bc) .bc) .bc) .bc) .bc) .bc) (.cut ⟨70,0,465,0,123,[3]⟩
    .bc (.cut ⟨0,17,256,0,92,[]⟩
    (.cut ⟨0,1,186,0,39,[17]⟩
    (.cut ⟨0,8,100,0,50,[16]⟩
    (.cut ⟨0,9,40,0,0,[15]⟩
    (.cut ⟨15,0,0,0,5,[]⟩
    (.cut ⟨13,0,0,0,7,[13]⟩
    (.cut ⟨0,28,6,0,12,[12]⟩
    (.cut ⟨9,0,4,0,2,[11]⟩
    (.cut ⟨9,0,2,0,1,[10]⟩
    (.num 4 15 TR31.Binary.Leaf0365.groups TR31.Binary.Leaf0365.valid) (.num 3 15 TR31.Binary.Leaf0016.groups TR31.Binary.Leaf0016.valid)) (.num 3 16 TR31.Binary.Leaf0064.groups TR31.Binary.Leaf0064.valid)) (.num 3 17 TR31.Binary.Leaf0106.groups TR31.Binary.Leaf0106.valid)) (.num 3 18 TR31.Binary.Leaf0131.groups TR31.Binary.Leaf0131.valid)) (.num 3 19 TR31.Binary.Leaf0152.groups TR31.Binary.Leaf0152.valid)) .bc) .bc) .bc) .bc)))
    (.cut ⟨453,906,0,310,0,[]⟩
    .bc (.cut ⟨401,0,41,0,2,[18]⟩
    .bc (.cut ⟨308,310,93,61,0,[]⟩
    (.cut ⟨93,23,0,2,0,[]⟩
    .bc (.cut ⟨75,11,0,0,0,[16]⟩
    (.num 3 21 TR31.Binary.Leaf0175.groups TR31.Binary.Leaf0175.valid) (.cut ⟨58,12,18,2,0,[]⟩
    (.num 3 20 TR31.Binary.Leaf0167.groups TR31.Binary.Leaf0167.valid) (.cut ⟨58,4,17,2,0,[14]⟩
    .bc (.cut ⟨45,0,17,0,0,[13]⟩
    (.num 3 18 TR31.Binary.Leaf0142.groups TR31.Binary.Leaf0142.valid) (.cut ⟨33,2,30,0,0,[]⟩
    (.num 3 17 TR31.Binary.Leaf0114.groups TR31.Binary.Leaf0114.valid) (.cut ⟨33,0,15,0,0,[]⟩
    .bc (.cut ⟨25,0,12,0,0,[]⟩
    (.num 3 15 TR31.Binary.Leaf0033.groups TR31.Binary.Leaf0033.valid) (.num 4 15 TR31.Binary.Leaf0434.groups TR31.Binary.Leaf0434.valid))))))))) (.cut ⟨279,125,37,62,35,[16]⟩
    .bc (.cut ⟨214,62,66,31,0,[15]⟩
    (.cut ⟨65,62,0,2,0,[]⟩
    .bc (.cut ⟨50,58,0,26,0,[14]⟩
    (.num 3 19 TR31.Binary.Leaf0159.groups TR31.Binary.Leaf0159.valid) (.cut ⟨50,4,0,2,0,[13]⟩
    .bc (.cut ⟨38,26,0,0,0,[12]⟩
    (.num 3 17 TR31.Binary.Leaf0120.groups TR31.Binary.Leaf0120.valid) (.cut ⟨27,28,12,0,0,[]⟩
    (.num 3 16 TR31.Binary.Leaf0081.groups TR31.Binary.Leaf0081.valid) (.cut ⟨27,28,0,14,0,[]⟩
    .bc (.num 4 15 TR31.Binary.Leaf0486.groups TR31.Binary.Leaf0486.valid))))))) (.cut ⟨156,62,131,0,0,[14]⟩
    (.cut ⟨58,10,0,1,0,[]⟩
    .bc (.cut ⟨45,4,0,2,0,[13]⟩
    (.num 3 18 TR31.Binary.Leaf0143.groups TR31.Binary.Leaf0143.valid) (.cut ⟨33,0,13,0,0,[12]⟩
    (.num 3 17 TR31.Binary.Leaf0117.groups TR31.Binary.Leaf0117.valid) (.cut ⟨33,0,12,0,0,[]⟩
    .bc (.cut ⟨24,0,12,0,0,[]⟩
    (.num 3 15 TR31.Binary.Leaf0040.groups TR31.Binary.Leaf0040.valid) (.num 4 15 TR31.Binary.Leaf0432.groups TR31.Binary.Leaf0432.valid)))))) (.cut ⟨156,46,14,23,0,[]⟩
    .bc (.cut ⟨115,0,14,0,0,[12]⟩
    (.cut ⟨41,17,0,0,0,[]⟩
    .bc (.cut ⟨30,17,0,0,0,[]⟩
    (.num 3 16 TR31.Binary.Leaf0082.groups TR31.Binary.Leaf0082.valid) (.cut ⟨21,11,11,3,0,[]⟩
    (.num 3 15 TR31.Binary.Leaf0043.groups TR31.Binary.Leaf0043.valid) (.num 4 15 TR31.Binary.Leaf0435.groups TR31.Binary.Leaf0435.valid)))) (.cut ⟨79,23,55,3,0,[]⟩
    (.cut ⟨25,79,0,2,0,[]⟩
    (.num 3 16 TR31.Binary.Leaf0079.groups TR31.Binary.Leaf0079.valid) (.cut ⟨25,37,0,18,0,[10]⟩
    .bc (.num 4 15 TR31.Binary.Leaf0497.groups TR31.Binary.Leaf0497.valid))) (.cut ⟨50,12,91,3,0,[10]⟩
    (.cut ⟨29,0,0,0,0,[]⟩
    .bc (.num 4 15 TR31.Binary.Leaf0482.groups TR31.Binary.Leaf0482.valid)) (.cut ⟨50,4,35,2,0,[9]⟩
    .bc (.cut ⟨31,1,35,0,0,[8]⟩
    (.num 4 14 TR31.Binary.Leaf0307.groups TR31.Binary.Leaf0307.valid) (.cut ⟨31,0,1,0,0,[]⟩
    (.num 4 13 TR31.Binary.Leaf0219.groups TR31.Binary.Leaf0219.valid) (.num 5 13 TR31.Binary.Leaf0882.groups TR31.Binary.Leaf0882.valid)))))))))))))) := by decide +kernel

theorem r_6_27_2330 (rules : Rules) : Goal 6 27 2330 :=
  fastProve rules plain (fun h => False.elim (h rfl)) test_r_6_27_2330

end TR31.Forest.High
