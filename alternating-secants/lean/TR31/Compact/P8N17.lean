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

private theorem test_r_8_17_333 : fastRoot Node.promoteCheck 8 17 333 157 156 10
    ⟨8,16,157,156,0,0,[([255,383,447,479,495,503,507,509,510,639,703,735,751,759,763,765,766,831,863,879,887,891,893,894,927,943,951,955,957,958,1151,1215,1247,1263,1271,1275,1277,1278,1343,1599,1823,1839,1847,1851,1853,1854,2175,2239,2271,2287,2295,2299,2301,2302,2367,2623,2847,2863,2871,2875,2877,2878,4223,4287,4319,4335,4343,4347,4349,4350,4415,4671,4895,4911,4919,4923,4925,4926,8319,8383,8415,8431,8439,8443,8445,8446,8511,8767,8991,9007,9015,9019,9021,9022,16511,16575,16607,16623,16631,16635,16637,16638,16703,16959,17183,17199,17207,17211,17213,17214,32895,32959,32991,33007,33015,33019,33021,33022,33087,33343,33567,33583,33591,33595,33597,33598],10)]⟩ ⟨9,16,156,157,0,0,[([64705,64706,64708,64712,64720,64736,64833,64897,64960,65089,65153,65216,65281,65282,65284,65288,65296,65312,65344,65408],10)]⟩
    (.cut ⟨87,17,0,6,0,[6]⟩
    (.dual (.cut ⟨11,0,223,0,0,[6]⟩
    (.cut ⟨27,0,3,0,0,[6]⟩
    (.dual (.cut ⟨11,0,45,0,0,[]⟩
    (.cut ⟨11,0,1,0,0,[]⟩
    (.dual (.cut ⟨7,0,1,0,7,[]⟩
    (.num 5 10 TR31.Binary.Compact0168.groups TR31.Binary.Compact0168.valid) (.num 4 10 TR31.Binary.Compact0050.groups TR31.Binary.Compact0050.valid))) (.cut ⟨7,0,0,0,0,[]⟩
    (.num 5 10 TR31.Binary.Compact0107.groups TR31.Binary.Compact0107.valid) (.num 4 10 TR31.Binary.Compact0050.groups TR31.Binary.Compact0050.valid))) (.cut ⟨11,0,0,0,11,[]⟩
    (.cut ⟨0,5,23,1,0,[4]⟩
    (.num 5 10 TR31.Binary.Compact0134.groups TR31.Binary.Compact0134.valid) (.num 4 10 TR31.Binary.Compact0067.groups TR31.Binary.Compact0067.valid)) (.pro 28)))) (.cut ⟨13,0,0,0,0,[]⟩
    (.cut ⟨14,0,0,0,15,[]⟩
    (.dual (.cut ⟨0,0,18,0,0,[3]⟩
    (.num 5 10 TR31.Binary.Compact0138.groups TR31.Binary.Compact0138.valid) (.num 4 10 TR31.Binary.Compact0051.groups TR31.Binary.Compact0051.valid))) (.pro 30)) (.pro 35))) (.cut ⟨11,0,71,0,0,[8]⟩
    .bc (.cut ⟨3,0,0,0,26,[8]⟩
    (.cut ⟨6,0,0,0,3,[5]⟩
    (.cut ⟨0,0,33,0,1,[4]⟩
    (.num 5 10 TR31.Binary.Compact0117.groups TR31.Binary.Compact0117.valid) .bc) (.cut ⟨0,0,20,0,0,[]⟩
    (.num 4 10 TR31.Binary.Compact0043.groups TR31.Binary.Compact0043.valid) .bc)) (.cut ⟨3,0,6,0,0,[0]⟩
    (.num 4 11 TR31.Binary.Compact0193.groups TR31.Binary.Compact0193.valid) (.num 3 11 TR31.Binary.Compact0024.groups TR31.Binary.Compact0024.valid)))))) (.cut ⟨29,0,70,0,0,[6,5]⟩
    (.cut ⟨33,0,0,0,0,[6]⟩
    (.dual (.cut ⟨3,0,82,0,0,[]⟩
    (.cut ⟨10,0,0,0,0,[]⟩
    (.dual (.cut ⟨7,0,0,0,4,[]⟩
    (.num 5 10 TR31.Binary.Compact0172.groups TR31.Binary.Compact0172.valid) (.num 4 10 TR31.Binary.Compact0054.groups TR31.Binary.Compact0054.valid))) (.cut ⟨8,0,0,0,0,[]⟩
    (.num 5 10 TR31.Binary.Compact0035.groups TR31.Binary.Compact0035.valid) (.num 4 10 TR31.Binary.Compact0098.groups TR31.Binary.Compact0098.valid))) (.cut ⟨0,0,46,0,25,[]⟩
    (.cut ⟨0,0,5,0,0,[4]⟩
    (.num 5 10 TR31.Binary.Compact0157.groups TR31.Binary.Compact0157.valid) .bc) .bc))) (.cut ⟨12,0,31,0,0,[]⟩
    (.cut ⟨11,0,3,0,0,[]⟩
    (.dual (.cut ⟨7,0,1,0,7,[]⟩
    (.num 5 10 TR31.Binary.Compact0169.groups TR31.Binary.Compact0169.valid) (.num 4 10 TR31.Binary.Compact0050.groups TR31.Binary.Compact0050.valid))) (.cut ⟨7,0,0,0,0,[]⟩
    (.num 5 10 TR31.Binary.Compact0125.groups TR31.Binary.Compact0125.valid) (.num 4 10 TR31.Binary.Compact0050.groups TR31.Binary.Compact0050.valid))) (.cut ⟨0,0,44,0,2,[]⟩
    (.cut ⟨7,0,0,0,0,[4]⟩
    (.num 5 10 TR31.Binary.Compact0089.groups TR31.Binary.Compact0089.valid) (.num 4 10 TR31.Binary.Compact0100.groups TR31.Binary.Compact0100.valid)) .bc))) (.cut ⟨12,1,12,0,55,[0]⟩
    (.cut ⟨10,0,4,0,0,[5]⟩
    (.cut ⟨0,6,57,0,0,[]⟩
    (.dual (.cut ⟨0,0,31,0,0,[]⟩
    (.pro 25) .bc)) .bc) (.cut ⟨10,0,1,0,32,[]⟩
    (.cut ⟨0,3,1,0,0,[4]⟩
    (.num 5 10 TR31.Binary.Compact0141.groups TR31.Binary.Compact0141.valid) .bc) (.pro 4))) (.pro 40))))
    (.dual (.cut ⟨59,0,141,0,4,[6]⟩
    (.cut ⟨48,0,8,0,0,[6,6]⟩
    (.cut ⟨33,0,10,0,0,[]⟩
    (.dual (.cut ⟨16,0,35,0,0,[]⟩
    .bc (.cut ⟨10,0,0,0,4,[]⟩
    (.cut ⟨6,0,6,0,0,[4]⟩
    (.num 5 10 TR31.Binary.Compact0159.groups TR31.Binary.Compact0159.valid) (.num 4 10 TR31.Binary.Compact0055.groups TR31.Binary.Compact0055.valid)) (.cut ⟨3,0,4,0,0,[]⟩
    (.num 4 10 TR31.Binary.Compact0073.groups TR31.Binary.Compact0073.valid) (.num 3 10 TR31.Binary.Compact0016.groups TR31.Binary.Compact0016.valid))))) (.cut ⟨11,0,25,0,0,[]⟩
    (.cut ⟨12,0,0,0,0,[]⟩
    (.dual (.cut ⟨7,0,1,0,7,[]⟩
    (.num 5 10 TR31.Binary.Compact0169.groups TR31.Binary.Compact0169.valid) (.num 4 10 TR31.Binary.Compact0050.groups TR31.Binary.Compact0050.valid))) (.cut ⟨7,0,0,0,0,[]⟩
    (.num 5 10 TR31.Binary.Compact0135.groups TR31.Binary.Compact0135.valid) (.num 4 10 TR31.Binary.Compact0054.groups TR31.Binary.Compact0054.valid))) (.cut ⟨11,0,0,0,0,[]⟩
    .bc (.pro 28)))) (.cut ⟨20,0,16,0,0,[0]⟩
    (.cut ⟨11,0,43,0,0,[5]⟩
    (.cut ⟨11,0,0,0,0,[]⟩
    (.dual (.cut ⟨6,0,11,0,0,[]⟩
    (.num 5 10 TR31.Binary.Compact0140.groups TR31.Binary.Compact0140.valid) (.num 4 10 TR31.Binary.Compact0070.groups TR31.Binary.Compact0070.valid))) (.cut ⟨7,0,1,0,0,[]⟩
    (.num 5 10 TR31.Binary.Compact0036.groups TR31.Binary.Compact0036.valid) (.num 4 10 TR31.Binary.Compact0054.groups TR31.Binary.Compact0054.valid))) (.cut ⟨11,0,0,0,0,[]⟩
    (.cut ⟨0,0,37,0,0,[]⟩
    .bc .bc) (.pro 28))) (.pro 40))) (.cut ⟨4,0,238,0,0,[0]⟩
    (.cut ⟨20,1,0,0,0,[5]⟩
    (.cut ⟨18,1,0,0,0,[5]⟩
    (.cut ⟨12,1,0,0,0,[]⟩
    (.dual (.cut ⟨5,0,17,0,0,[]⟩
    (.num 5 10 TR31.Binary.Compact0143.groups TR31.Binary.Compact0143.valid) (.num 4 10 TR31.Binary.Compact0102.groups TR31.Binary.Compact0102.valid))) (.cut ⟨7,0,0,0,0,[]⟩
    (.num 5 10 TR31.Binary.Compact0088.groups TR31.Binary.Compact0088.valid) (.num 4 10 TR31.Binary.Compact0054.groups TR31.Binary.Compact0054.valid))) (.cut ⟨9,0,0,0,0,[]⟩
    (.cut ⟨0,10,17,0,0,[]⟩
    (.pro 25) (.num 4 10 TR31.Binary.Compact0057.groups TR31.Binary.Compact0057.valid)) (.cut ⟨2,0,6,0,0,[]⟩
    (.num 4 10 TR31.Binary.Compact0065.groups TR31.Binary.Compact0065.valid) (.num 3 10 TR31.Binary.Compact0005.groups TR31.Binary.Compact0005.valid)))) (.pro 40)) (.cut ⟨0,0,124,0,75,[]⟩
    (.cut ⟨0,0,0,0,0,[6]⟩
    (.cut ⟨0,0,52,0,26,[]⟩
    (.cut ⟨3,0,0,0,0,[4]⟩
    (.num 5 10 TR31.Binary.Compact0058.groups TR31.Binary.Compact0058.valid) (.num 4 10 TR31.Binary.Compact0104.groups TR31.Binary.Compact0104.valid)) .bc) .bc) .bc)))) := by decide +kernel

theorem r_8_17_333 (rules : Rules) (e : Extra Node.promoteCheck) (pr : Prior 8 17) : Goal 8 17 333 :=
  fastProve rules e (fun _ => pr) test_r_8_17_333

private theorem test_r_8_17_334 : fastRoot Node.promoteCheck 8 17 334 177 157 0
    ⟨8,16,176,157,0,0,[([8446,16511,16575,16607,16623,16631,16635,16637,16638,32895,32959,32991,33007,33015,33019,33021,33022],1)]⟩ ⟨9,16,156,177,0,0,[([2551,2555,2557,2558,4351,4479,4543,4575,4591,4599,4603,4605,4606,8447,8575,8639,8671,8687,8695,8699,8701,8702,16639,16767,16831,16863,16879,16887,16891,16893,16894,33023,33151,33215,33247,33263,33271,33275,33277,33278],1)]⟩
    (.cut ⟨97,14,0,3,0,[14]⟩
    (.dual (.cut ⟨22,0,217,0,2,[0]⟩
    (.cut ⟨26,0,19,0,0,[0,5]⟩
    (.dual (.cut ⟨10,0,46,0,0,[0]⟩
    (.cut ⟨11,0,0,0,0,[]⟩
    (.dual (.cut ⟨7,0,2,0,8,[]⟩
    (.num 5 10 TR31.Binary.Compact0165.groups TR31.Binary.Compact0165.valid) (.num 4 10 TR31.Binary.Compact0054.groups TR31.Binary.Compact0054.valid))) (.cut ⟨7,0,0,0,0,[]⟩
    (.num 5 10 TR31.Binary.Compact0075.groups TR31.Binary.Compact0075.valid) (.num 4 10 TR31.Binary.Compact0050.groups TR31.Binary.Compact0050.valid))) (.cut ⟨10,0,0,0,33,[0]⟩
    (.cut ⟨0,2,1,0,0,[4]⟩
    (.num 5 10 TR31.Binary.Compact0160.groups TR31.Binary.Compact0160.valid) .bc) (.pro 3)))) (.cut ⟨13,0,2,0,0,[]⟩
    (.cut ⟨3,0,49,0,0,[]⟩
    (.dual (.cut ⟨7,0,0,0,0,[]⟩
    (.num 5 10 TR31.Binary.Compact0123.groups TR31.Binary.Compact0123.valid) (.num 4 10 TR31.Binary.Compact0042.groups TR31.Binary.Compact0042.valid))) (.cut ⟨0,0,34,0,10,[]⟩
    (.num 5 10 TR31.Binary.Compact0115.groups TR31.Binary.Compact0115.valid) .bc)) (.pro 35))) (.cut ⟨0,0,187,0,27,[12]⟩
    (.cut ⟨10,0,2,0,0,[5]⟩
    (.cut ⟨2,0,54,0,2,[]⟩
    (.dual (.cut ⟨7,0,0,0,0,[3]⟩
    (.num 5 10 TR31.Binary.Compact0068.groups TR31.Binary.Compact0068.valid) (.num 4 10 TR31.Binary.Compact0065.groups TR31.Binary.Compact0065.valid))) (.cut ⟨0,0,34,0,14,[]⟩
    (.num 5 10 TR31.Binary.Compact0116.groups TR31.Binary.Compact0116.valid) .bc)) (.pro 35)) .bc))) (.cut ⟨38,0,79,0,0,[5]⟩
    (.cut ⟨33,0,0,0,0,[]⟩
    (.dual (.cut ⟨5,0,80,0,0,[]⟩
    (.cut ⟨10,0,0,0,0,[]⟩
    (.dual (.cut ⟨7,0,0,0,2,[]⟩
    (.num 5 10 TR31.Binary.Compact0173.groups TR31.Binary.Compact0173.valid) (.num 4 10 TR31.Binary.Compact0050.groups TR31.Binary.Compact0050.valid))) (.cut ⟨8,0,0,0,0,[]⟩
    (.num 5 10 TR31.Binary.Compact0034.groups TR31.Binary.Compact0034.valid) (.num 4 10 TR31.Binary.Compact0098.groups TR31.Binary.Compact0098.valid))) (.cut ⟨0,0,56,0,19,[]⟩
    (.cut ⟨0,0,7,0,0,[4]⟩
    (.num 5 10 TR31.Binary.Compact0154.groups TR31.Binary.Compact0154.valid) .bc) .bc))) (.cut ⟨11,0,25,0,0,[]⟩
    (.cut ⟨12,0,0,0,0,[]⟩
    (.dual (.cut ⟨7,0,1,0,7,[]⟩
    (.num 5 10 TR31.Binary.Compact0169.groups TR31.Binary.Compact0169.valid) (.num 4 10 TR31.Binary.Compact0050.groups TR31.Binary.Compact0050.valid))) (.cut ⟨7,0,0,0,0,[]⟩
    (.num 5 10 TR31.Binary.Compact0135.groups TR31.Binary.Compact0135.valid) (.num 4 10 TR31.Binary.Compact0054.groups TR31.Binary.Compact0054.valid))) (.cut ⟨11,0,0,0,0,[]⟩
    .bc (.pro 28)))) (.cut ⟨19,0,32,0,51,[]⟩
    (.cut ⟨10,0,3,0,0,[5]⟩
    (.cut ⟨3,0,50,0,0,[]⟩
    (.dual (.cut ⟨6,2,0,0,0,[]⟩
    (.num 5 10 TR31.Binary.Compact0161.groups TR31.Binary.Compact0161.valid) (.pro 6))) (.cut ⟨0,0,30,0,12,[]⟩
    (.num 5 10 TR31.Binary.Compact0124.groups TR31.Binary.Compact0124.valid) .bc)) (.cut ⟨10,0,0,0,31,[]⟩
    (.cut ⟨0,3,1,0,0,[4]⟩
    (.num 5 10 TR31.Binary.Compact0133.groups TR31.Binary.Compact0133.valid) .bc) (.pro 28))) (.pro 40))))
    (.dual (.cut ⟨58,0,156,0,6,[12]⟩
    (.cut ⟨48,0,8,0,0,[6]⟩
    (.cut ⟨34,0,3,0,0,[]⟩
    (.dual (.cut ⟨16,0,35,0,0,[]⟩
    .bc (.cut ⟨10,0,0,0,4,[]⟩
    (.cut ⟨6,0,6,0,0,[4]⟩
    (.num 5 10 TR31.Binary.Compact0159.groups TR31.Binary.Compact0159.valid) (.num 4 10 TR31.Binary.Compact0055.groups TR31.Binary.Compact0055.valid)) (.cut ⟨3,0,4,0,0,[]⟩
    (.num 4 10 TR31.Binary.Compact0073.groups TR31.Binary.Compact0073.valid) (.num 3 10 TR31.Binary.Compact0016.groups TR31.Binary.Compact0016.valid))))) (.cut ⟨12,0,18,0,0,[]⟩
    (.cut ⟨12,0,0,0,0,[]⟩
    (.dual (.cut ⟨7,0,2,0,8,[]⟩
    (.num 5 10 TR31.Binary.Compact0166.groups TR31.Binary.Compact0166.valid) (.num 4 10 TR31.Binary.Compact0054.groups TR31.Binary.Compact0054.valid))) (.cut ⟨7,0,0,0,0,[]⟩
    (.num 5 10 TR31.Binary.Compact0135.groups TR31.Binary.Compact0135.valid) (.num 4 10 TR31.Binary.Compact0054.groups TR31.Binary.Compact0054.valid))) (.cut ⟨0,0,40,0,0,[]⟩
    (.pro 30) .bc))) (.cut ⟨20,0,16,0,0,[]⟩
    (.cut ⟨10,0,48,0,0,[]⟩
    (.cut ⟨12,0,0,0,0,[]⟩
    (.dual (.cut ⟨0,0,30,0,6,[]⟩
    (.num 5 10 TR31.Binary.Compact0122.groups TR31.Binary.Compact0122.valid) .bc)) (.cut ⟨7,0,0,0,0,[]⟩
    (.num 5 10 TR31.Binary.Compact0089.groups TR31.Binary.Compact0089.valid) (.num 4 10 TR31.Binary.Compact0054.groups TR31.Binary.Compact0054.valid))) (.cut ⟨10,0,1,0,32,[]⟩
    (.cut ⟨0,3,1,0,0,[4]⟩
    (.num 5 10 TR31.Binary.Compact0141.groups TR31.Binary.Compact0141.valid) .bc) (.pro 4))) (.pro 40))) (.cut ⟨3,0,251,0,0,[12]⟩
    (.cut ⟨20,0,1,0,0,[]⟩
    (.cut ⟨18,1,1,0,0,[]⟩
    (.cut ⟨12,2,1,0,0,[]⟩
    (.dual (.cut ⟨5,0,17,0,0,[]⟩
    (.num 5 10 TR31.Binary.Compact0143.groups TR31.Binary.Compact0143.valid) (.num 4 10 TR31.Binary.Compact0102.groups TR31.Binary.Compact0102.valid))) (.cut ⟨7,0,0,0,0,[]⟩
    (.num 5 10 TR31.Binary.Compact0118.groups TR31.Binary.Compact0118.valid) (.num 4 10 TR31.Binary.Compact0054.groups TR31.Binary.Compact0054.valid))) (.cut ⟨9,0,0,0,0,[]⟩
    (.cut ⟨0,10,18,0,0,[]⟩
    (.pro 25) (.num 4 10 TR31.Binary.Compact0072.groups TR31.Binary.Compact0072.valid)) (.cut ⟨2,0,6,0,0,[]⟩
    (.num 4 10 TR31.Binary.Compact0065.groups TR31.Binary.Compact0065.valid) (.num 3 10 TR31.Binary.Compact0005.groups TR31.Binary.Compact0005.valid)))) (.pro 40)) (.cut ⟨0,0,121,0,76,[12]⟩
    (.cut ⟨0,0,0,0,0,[6]⟩
    (.cut ⟨0,0,53,0,27,[]⟩
    (.cut ⟨0,0,2,0,0,[4]⟩
    (.num 5 10 TR31.Binary.Compact0156.groups TR31.Binary.Compact0156.valid) .bc) .bc) .bc) .bc)))) := by decide +kernel

theorem r_8_17_334 (rules : Rules) (e : Extra Node.promoteCheck) (pr : Prior 8 17) : Goal 8 17 334 :=
  fastProve rules e (fun _ => pr) test_r_8_17_334

end TR31.Forest.Compact
