module
public import TR31.Binary.Leaves0190
public import TR31.Binary.Leaves0230
public import TR31.Binary.Leaves0240
public import TR31.Binary.Leaves0290
public import TR31.Binary.Leaves0510
public import TR31.Binary.Leaves0520
public import TR31.Binary.Leaves0530
public import TR31.Binary.Leaves0550
public import TR31.Binary.Leaves0560
public import TR31.Binary.Leaves0570
public import TR31.Binary.Leaves0580
public import TR31.Binary.Leaves0590
public import TR31.Binary.Leaves0600
public import TR31.Binary.Leaves0610
public import TR31.Binary.Leaves0620
public import TR31.Binary.Leaves0630
public import TR31.Binary.Leaves0640
public import TR31.Binary.Leaves0670
public import TR31.Binary.Leaves0680
public import TR31.Binary.Leaves0710
public import TR31.Binary.Leaves0730
public import TR31.Binary.Leaves0840
public import TR31.Binary.Leaves0850
public import TR31.Binary.Leaves0870
public import TR31.Binary.Leaves0880
public import TR31.Binary.Leaves0890
public import TR31.Binary.Leaves0900
public import TR31.Binary.Leaves0910
public import TR31.Binary.Leaves0920
public import TR31.Binary.Leaves0930
public import TR31.Binary.Leaves0940
public import TR31.Binary.Leaves0950
public import TR31.Binary.Leaves0970
public import TR31.Binary.Leaves0980
public import TR31.Binary.Leaves0990
public import TR31.Binary.Leaves1000
public import TR31.Binary.Leaves1010
public import TR31.Binary.Leaves1020
public import TR31.Binary.Leaves1030
public import TR31.Binary.Leaves1040
public import TR31.Forest
public import TR31.ForestFast

/- Emitted by code/orbit/forest.py. -/
@[expose] public section
namespace TR31.Forest.High
set_option maxRecDepth 85000
set_option maxHeartbeats 150000000
set_option Elab.async false

private theorem test_r_9_18_593 : fastRoot basic 9 18 593 281 296 8
    ⟨9,17,281,296,0,0,[([511,767,895,959,991,1007,1015,1019,1021,1022,1279,1407,1471,1503,1519,1527,1531,1533,1534,1663,1727,1759,1775,1783,1787,1789,1790,1855,1887,1903,1911,1915,1917,1918,2303,2431,2495,2527,2543,2551,2555,2557,2558,2687,3199,3647,3679,3695,3703,3707,3709,3710,4351,4479,4543,4575,4591,4599,4603,4605,4606,4735,5247,5695,5727,5743,5751,5755,5757,5758,8447,8575,8639,8671,8687,8695,8699,8701,8702,8831,9343,9791,9823,9839,9847,9851,9853,9854,16639,16767,16831,16863,16879,16887,16891,16893,16894,17023,17535,17983,18015,18031,18039,18043,18045,18046,33023,33151,33215,33247,33263,33271,33275,33277,33278,33407,33919,34367,34399,34415,34423,34427,34429,34430,65791,65919,65983,66015,66031,66039,66043,66045,66046,66175,66687,67135,67167,67183,67191,67195,67197,67198],7),([959,991,1007,1015,1019,1021,1022,1279,1407,1471,1503,1519,1527,1531,1533,1534,1663,1727,1759,1775,1783,1787,1789,1790,1855,1887,1903,1911,1915,1917,1918,2303,2431,2495,2527,2543,2551,2555,2557,2558,2687,3199,3647,3679,3695,3703,3707,3709,3710,4351,4479,4543,4575,4591,4599,4603,4605,4606,4735,5247,5695,5727,5743,5751,5755,5757,5758,8447,8575,8639,8671,8687,8695,8699,8701,8702,8831,9343,9791,9823,9839,9847,9851,9853,9854,16639,16767,16831,16863,16879,16887,16891,16893,16894,17023,17535,17983,18015,18031,18039,18043,18045,18046,33023,33151,33215,33247,33263,33271,33275,33277,33278,33407,33919,34367,34399,34415,34423,34427,34429,34430,65791,65919,65983,66015,66031,66039,66043,66045,66046,66175,66687,67135,67167,67183,67191,67195,67197,67198],1)]⟩ ⟨9,17,296,281,0,0,[([129409,129410,129412,129416,129424,129440,129472,129665,129793,129920,130177,130305,130432,130561,130562,130564,130568,130576,130592,130624,130688,130816],7),([129416,129424,129440,129472,129665,129793,129920,130177,130305,130432,130561,130562,130564,130568,130576,130592,130624,130688,130816],1)]⟩
    (.cut ⟨128,296,0,65,0,[7,7]⟩
    (.cut ⟨81,128,0,10,0,[7,7]⟩
    (.cut ⟨42,81,0,2,0,[9]⟩
    (.cut ⟨22,42,0,13,0,[9]⟩
    (.num 4 13 TR31.Binary.Leaf0239.groups TR31.Binary.Leaf0239.valid) (.num 5 13 TR31.Binary.Leaf0857.groups TR31.Binary.Leaf0857.valid)) (.cut ⟨14,77,38,5,0,[6]⟩
    (.num 5 13 TR31.Binary.Leaf0894.groups TR31.Binary.Leaf0894.valid) (.cut ⟨0,39,66,0,0,[5]⟩
    (.num 5 12 TR31.Binary.Leaf0631.groups TR31.Binary.Leaf0631.valid) .bc))) (.cut ⟨28,108,72,12,0,[7,7,6]⟩
    (.cut ⟨26,46,0,23,0,[]⟩
    (.num 5 13 TR31.Binary.Leaf0908.groups TR31.Binary.Leaf0908.valid) (.cut ⟨11,0,24,0,0,[5]⟩
    (.num 5 12 TR31.Binary.Leaf0600.groups TR31.Binary.Leaf0600.valid) (.num 6 12 TR31.Binary.Leaf0990.groups TR31.Binary.Leaf0990.valid))) (.cut ⟨28,47,0,13,0,[0,5]⟩
    .bc (.cut ⟨16,0,0,0,0,[0,4]⟩
    (.num 6 12 TR31.Binary.Leaf0977.groups TR31.Binary.Leaf0977.valid) (.num 5 12 TR31.Binary.Leaf0564.groups TR31.Binary.Leaf0564.valid))))) (.cut ⟨61,83,76,41,26,[7,9,6]⟩
    (.cut ⟨25,167,12,23,6,[7,9,5]⟩
    (.cut ⟨16,74,27,5,0,[9,4]⟩
    (.num 5 13 TR31.Binary.Leaf0879.groups TR31.Binary.Leaf0879.valid) (.cut ⟨0,45,60,0,0,[5]⟩
    (.num 5 12 TR31.Binary.Leaf0625.groups TR31.Binary.Leaf0625.valid) .bc)) (.cut ⟨25,0,44,0,22,[5]⟩
    .bc (.cut ⟨20,0,0,0,19,[]⟩
    (.num 6 12 TR31.Binary.Leaf1035.groups TR31.Binary.Leaf1035.valid) (.num 5 12 TR31.Binary.Leaf0521.groups TR31.Binary.Leaf0521.valid)))) (.cut ⟨36,33,0,16,31,[7,0,5]⟩
    (.cut ⟨25,0,41,0,20,[5]⟩
    .bc (.cut ⟨21,0,0,0,12,[]⟩
    (.num 6 12 TR31.Binary.Leaf1040.groups TR31.Binary.Leaf1040.valid) (.num 5 12 TR31.Binary.Leaf0518.groups TR31.Binary.Leaf0518.valid))) (.cut ⟨17,0,0,0,3,[0,4]⟩
    (.cut ⟨19,0,0,0,0,[5]⟩
    .bc (.num 5 12 TR31.Binary.Leaf0529.groups TR31.Binary.Leaf0529.valid)) (.num 5 13 TR31.Binary.Leaf0719.groups TR31.Binary.Leaf0719.valid)))))
    (.cut ⟨144,224,0,24,0,[7,7]⟩
    (.cut ⟨72,201,0,35,0,[0]⟩
    (.cut ⟨42,80,0,2,0,[]⟩
    (.cut ⟨22,42,0,13,0,[]⟩
    (.num 4 13 TR31.Binary.Leaf0239.groups TR31.Binary.Leaf0239.valid) (.num 5 13 TR31.Binary.Leaf0857.groups TR31.Binary.Leaf0857.valid)) (.cut ⟨14,76,38,5,0,[6]⟩
    (.num 5 13 TR31.Binary.Leaf0894.groups TR31.Binary.Leaf0894.valid) (.cut ⟨0,36,66,0,0,[5]⟩
    (.num 5 12 TR31.Binary.Leaf0632.groups TR31.Binary.Leaf0632.valid) .bc))) (.cut ⟨27,131,53,65,11,[6,6]⟩
    (.cut ⟨19,62,5,3,0,[4]⟩
    (.num 5 13 TR31.Binary.Leaf0873.groups TR31.Binary.Leaf0873.valid) (.cut ⟨0,56,42,28,0,[5]⟩
    (.num 5 12 TR31.Binary.Leaf0610.groups TR31.Binary.Leaf0610.valid) .bc)) (.cut ⟨13,18,49,8,24,[6,5]⟩
    (.cut ⟨0,90,0,45,0,[4]⟩
    (.num 5 12 TR31.Binary.Leaf0592.groups TR31.Binary.Leaf0592.valid) .bc) (.cut ⟨13,0,31,0,7,[4]⟩
    .bc (.num 5 12 TR31.Binary.Leaf0574.groups TR31.Binary.Leaf0574.valid))))) (.cut ⟨72,88,76,43,38,[0,7,6]⟩
    (.cut ⟨25,183,0,91,0,[7,0,5]⟩
    (.cut ⟨20,33,38,16,0,[]⟩
    (.num 5 13 TR31.Binary.Leaf0903.groups TR31.Binary.Leaf0903.valid) (.cut ⟨20,0,0,0,0,[5]⟩
    .bc (.num 6 12 TR31.Binary.Leaf0941.groups TR31.Binary.Leaf0941.valid))) (.cut ⟨12,0,42,0,21,[6,5]⟩
    (.cut ⟨0,90,0,16,0,[4]⟩
    (.num 5 12 TR31.Binary.Leaf0594.groups TR31.Binary.Leaf0594.valid) .bc) (.cut ⟨12,9,27,4,7,[]⟩
    .bc (.num 5 12 TR31.Binary.Leaf0576.groups TR31.Binary.Leaf0576.valid)))) (.cut ⟨48,0,0,0,62,[3,6,5]⟩
    (.cut ⟨24,0,12,0,6,[3,6,5]⟩
    .bc (.cut ⟨21,0,0,0,18,[]⟩
    (.num 6 12 TR31.Binary.Leaf1043.groups TR31.Binary.Leaf1043.valid) (.num 5 12 TR31.Binary.Leaf0517.groups TR31.Binary.Leaf0517.valid))) (.cut ⟨27,0,0,0,11,[]⟩
    (.cut ⟨0,70,0,35,0,[5]⟩
    (.num 6 12 TR31.Binary.Leaf0940.groups TR31.Binary.Leaf0940.valid) .bc) (.num 5 13 TR31.Binary.Leaf0671.groups TR31.Binary.Leaf0671.valid))))) := by decide +kernel

theorem r_9_18_593 (rules : Rules) : Goal 9 18 593 :=
  fastProve rules plain (fun h => False.elim (h rfl)) test_r_9_18_593

private theorem test_r_9_19_1015 : fastRoot basic 9 19 1015 509 480 13
    ⟨9,18,509,480,0,0,[([511,767,895,959,991,1007,1015,1019,1021,1022,1279,1407,1471,1503,1519,1527,1531,1533,1534,1663,1727,1759,1775,1783,1787,1789,1790,1855,1887,1903,1911,1915,1917,1918,2303,2431,2495,2527,2543,2551,2555,2557,2558,2687,3199,3647,3679,3695,3703,3707,3709,3710,4351,4479,4543,4575,4591,4599,4603,4605,4606,4735,5247,5695,5727,5743,5751,5755,5757,5758,8447,8575,8639,8671,8687,8695,8699,8701,8702,8831,9343,9791,9823,9839,9847,9851,9853,9854,16639,16767,16831,16863,16879,16887,16891,16893,16894,17023,17535,17983,18015,18031,18039,18043,18045,18046,33023,33151,33215,33247,33263,33271,33275,33277,33278,33407,33919,34367,34399,34415,34423,34427,34429,34430,65791,65919,65983,66015,66031,66039,66043,66045,66046,66175,66687,67135,67167,67183,67191,67195,67197,67198,131327,131455,131519,131551,131567,131575,131579,131581,131582,131711,132223,132671,132703,132719,132727,132731,132733,132734],13)]⟩ ⟨10,18,480,509,0,0,[([260481,260482,260484,260488,260496,260512,260544,260737,260865,260992,261249,261377,261504,261633,261634,261636,261640,261648,261664,261696,261760,261888],13)]⟩
    (.cut ⟨251,240,0,16,0,[7]⟩
    (.cut ⟨139,257,0,8,0,[7]⟩
    (.cut ⟨65,250,0,1,0,[9]⟩
    (.cut ⟨27,188,0,0,0,[9]⟩
    (.cut ⟨24,27,0,3,0,[9]⟩
    (.num 4 13 TR31.Binary.Leaf0240.groups TR31.Binary.Leaf0240.valid) (.num 5 13 TR31.Binary.Leaf0852.groups TR31.Binary.Leaf0852.valid)) (.cut ⟨27,8,40,1,0,[]⟩
    .bc (.cut ⟨8,4,40,2,0,[5]⟩
    (.num 5 12 TR31.Binary.Leaf0611.groups TR31.Binary.Leaf0611.valid) (.num 6 12 TR31.Binary.Leaf1010.groups TR31.Binary.Leaf1010.valid)))) (.cut ⟨24,198,22,64,22,[6]⟩
    (.cut ⟨17,75,1,2,0,[4]⟩
    (.num 5 13 TR31.Binary.Leaf0843.groups TR31.Binary.Leaf0843.valid) (.cut ⟨0,59,47,29,0,[5]⟩
    (.num 5 12 TR31.Binary.Leaf0618.groups TR31.Binary.Leaf0618.valid) .bc)) (.cut ⟨24,0,0,0,1,[5]⟩
    .bc (.cut ⟨0,64,0,32,0,[]⟩
    (.num 6 12 TR31.Binary.Leaf0924.groups TR31.Binary.Leaf0924.valid) .bc)))) (.cut ⟨69,120,59,60,27,[7,6]⟩
    (.cut ⟨23,170,6,3,0,[5]⟩
    (.cut ⟨20,64,27,24,0,[]⟩
    (.num 5 13 TR31.Binary.Leaf0903.groups TR31.Binary.Leaf0903.valid) (.cut ⟨20,0,0,0,0,[5]⟩
    (.num 5 12 TR31.Binary.Leaf0590.groups TR31.Binary.Leaf0590.valid) (.num 6 12 TR31.Binary.Leaf0943.groups TR31.Binary.Leaf0943.valid))) (.cut ⟨0,82,80,41,0,[5]⟩
    (.cut ⟨2,85,0,24,0,[]⟩
    (.num 5 12 TR31.Binary.Leaf0601.groups TR31.Binary.Leaf0601.valid) (.num 6 12 TR31.Binary.Leaf1044.groups TR31.Binary.Leaf1044.valid)) .bc)) (.cut ⟨46,4,0,2,10,[5]⟩
    (.cut ⟨23,55,0,27,51,[5]⟩
    .bc (.cut ⟨14,0,0,0,5,[4]⟩
    (.num 6 12 TR31.Binary.Leaf1005.groups TR31.Binary.Leaf1005.valid) (.num 5 12 TR31.Binary.Leaf0568.groups TR31.Binary.Leaf0568.valid))) (.cut ⟨26,0,0,0,11,[4]⟩
    (.cut ⟨0,73,1,0,0,[5]⟩
    (.num 6 12 TR31.Binary.Leaf0945.groups TR31.Binary.Leaf0945.valid) (.num 5 12 TR31.Binary.Leaf0586.groups TR31.Binary.Leaf0586.valid)) (.num 5 13 TR31.Binary.Leaf0689.groups TR31.Binary.Leaf0689.valid))))) (.cut ⟨114,0,231,0,0,[7,6]⟩
    (.cut ⟨80,112,13,30,7,[7]⟩
    .bc (.cut ⟨50,0,0,0,21,[5]⟩
    (.cut ⟨30,0,20,0,7,[5]⟩
    .bc (.cut ⟨20,0,0,0,12,[]⟩
    (.num 6 12 TR31.Binary.Leaf0999.groups TR31.Binary.Leaf0999.valid) (.num 5 12 TR31.Binary.Leaf0523.groups TR31.Binary.Leaf0523.valid))) (.cut ⟨27,0,0,0,12,[]⟩
    (.cut ⟨17,0,2,0,2,[5]⟩
    (.num 6 12 TR31.Binary.Leaf1028.groups TR31.Binary.Leaf1028.valid) (.num 5 12 TR31.Binary.Leaf0557.groups TR31.Binary.Leaf0557.valid)) (.num 5 13 TR31.Binary.Leaf0672.groups TR31.Binary.Leaf0672.valid)))) (.cut ⟨55,0,119,0,3,[0]⟩
    (.cut ⟨39,0,121,0,0,[6]⟩
    .bc (.cut ⟨30,0,0,0,3,[]⟩
    (.cut ⟨9,15,43,7,25,[5]⟩
    .bc (.num 5 12 TR31.Binary.Leaf0580.groups TR31.Binary.Leaf0580.valid)) (.num 5 13 TR31.Binary.Leaf0648.groups TR31.Binary.Leaf0648.valid))) (.cut ⟨26,0,0,0,26,[0]⟩
    (.cut ⟨0,19,126,0,0,[6]⟩
    (.cut ⟨19,0,4,0,4,[]⟩
    (.num 6 12 TR31.Binary.Leaf0996.groups TR31.Binary.Leaf0996.valid) (.num 5 12 TR31.Binary.Leaf0535.groups TR31.Binary.Leaf0535.valid)) (.num 5 13 TR31.Binary.Leaf0845.groups TR31.Binary.Leaf0845.valid)) (.cut ⟨3,0,0,0,0,[0]⟩
    (.num 5 13 TR31.Binary.Leaf0734.groups TR31.Binary.Leaf0734.valid) (.num 4 13 TR31.Binary.Leaf0194.groups TR31.Binary.Leaf0194.valid))))))
    (.cut ⟨267,254,0,15,0,[7]⟩
    (.cut ⟨122,307,0,0,0,[0]⟩
    (.cut ⟨44,315,0,125,0,[]⟩
    (.cut ⟨26,79,0,10,0,[]⟩
    (.num 4 14 TR31.Binary.Leaf0299.groups TR31.Binary.Leaf0299.valid) (.cut ⟨26,0,10,0,5,[7]⟩
    .bc (.num 5 13 TR31.Binary.Leaf0875.groups TR31.Binary.Leaf0875.valid))) (.cut ⟨21,65,47,7,0,[7]⟩
    (.cut ⟨23,31,0,1,0,[]⟩
    .bc (.num 5 13 TR31.Binary.Leaf0919.groups TR31.Binary.Leaf0919.valid)) (.cut ⟨0,125,70,0,0,[6]⟩
    (.num 5 13 TR31.Binary.Leaf0921.groups TR31.Binary.Leaf0921.valid) .bc))) (.cut ⟨87,1,91,0,0,[6]⟩
    .bc (.cut ⟨36,0,113,0,0,[6]⟩
    (.cut ⟨24,37,13,18,0,[]⟩
    (.num 5 13 TR31.Binary.Leaf0906.groups TR31.Binary.Leaf0906.valid) (.cut ⟨8,0,40,0,0,[5]⟩
    (.num 5 12 TR31.Binary.Leaf0626.groups TR31.Binary.Leaf0626.valid) (.num 6 12 TR31.Binary.Leaf1019.groups TR31.Binary.Leaf1019.valid))) (.cut ⟨36,0,0,0,82,[]⟩
    .bc (.cut ⟨19,0,0,0,0,[]⟩
    (.num 6 12 TR31.Binary.Leaf0958.groups TR31.Binary.Leaf0958.valid) (.num 5 12 TR31.Binary.Leaf0537.groups TR31.Binary.Leaf0537.valid)))))) (.cut ⟨136,112,142,18,35,[0,7]⟩
    (.cut ⟨61,233,0,67,0,[7,5]⟩
    (.cut ⟨32,104,36,0,0,[]⟩
    (.cut ⟨22,32,0,0,0,[]⟩
    (.num 4 13 TR31.Binary.Leaf0239.groups TR31.Binary.Leaf0239.valid) (.num 5 13 TR31.Binary.Leaf0859.groups TR31.Binary.Leaf0859.valid)) (.cut ⟨32,0,28,0,0,[]⟩
    .bc (.cut ⟨13,0,28,0,0,[]⟩
    (.num 5 12 TR31.Binary.Leaf0612.groups TR31.Binary.Leaf0612.valid) (.num 6 12 TR31.Binary.Leaf0976.groups TR31.Binary.Leaf0976.valid)))) (.cut ⟨23,49,105,24,0,[6,6]⟩
    (.cut ⟨8,140,0,9,0,[]⟩
    (.num 5 13 TR31.Binary.Leaf0885.groups TR31.Binary.Leaf0885.valid) (.cut ⟨0,61,30,30,0,[5]⟩
    (.num 5 12 TR31.Binary.Leaf0637.groups TR31.Binary.Leaf0637.valid) .bc)) (.cut ⟨23,47,0,23,44,[5]⟩
    .bc (.cut ⟨13,8,0,1,0,[4]⟩
    (.num 6 12 TR31.Binary.Leaf0992.groups TR31.Binary.Leaf0992.valid) (.num 5 12 TR31.Binary.Leaf0573.groups TR31.Binary.Leaf0573.valid))))) (.cut ⟨79,91,54,45,95,[6,6]⟩
    .bc (.cut ⟨48,0,0,0,10,[5]⟩
    (.cut ⟨31,19,0,0,45,[5]⟩
    .bc (.cut ⟨19,0,0,0,5,[]⟩
    (.num 6 12 TR31.Binary.Leaf0980.groups TR31.Binary.Leaf0980.valid) (.num 5 12 TR31.Binary.Leaf0533.groups TR31.Binary.Leaf0533.valid))) (.cut ⟨27,0,0,0,0,[]⟩
    (.cut ⟨0,57,29,0,1,[]⟩
    (.num 6 12 TR31.Binary.Leaf0934.groups TR31.Binary.Leaf0934.valid) .bc) (.num 5 13 TR31.Binary.Leaf0671.groups TR31.Binary.Leaf0671.valid)))))) := by decide +kernel

theorem r_9_19_1015 (rules : Rules) : Goal 9 19 1015 :=
  fastProve rules plain (fun h => False.elim (h rfl)) test_r_9_19_1015

end TR31.Forest.High
