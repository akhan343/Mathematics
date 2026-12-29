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
public import TR31.Compact.Block180
public import TR31.Forest
public import TR31.ForestFast
public import TR31.NodePromoteCheck

/- Emitted by code/orbit/forest.py. -/
@[expose] public section
namespace TR31.Forest.Compact
set_option maxRecDepth 85000
set_option maxHeartbeats 150000000
set_option Elab.async false

private theorem test_r_7_16_178 : fastRoot Node.promoteCheck 7 16 178 100 78 0
    ⟨7,15,100,78,0,0,[]⟩ ⟨9,15,78,100,0,0,[]⟩
    (.cut ⟨52,1,0,0,0,[]⟩
    (.cut ⟨33,9,0,0,0,[]⟩
    (.dual (.cut ⟨15,0,42,0,0,[]⟩
    .bc (.cut ⟨10,0,0,0,15,[]⟩
    (.cut ⟨5,0,0,0,0,[4]⟩
    (.num 5 10 TR31.Binary.Compact0179.groups TR31.Binary.Compact0179.valid) (.num 4 10 TR31.Binary.Compact0056.groups TR31.Binary.Compact0056.valid)) (.cut ⟨3,0,3,0,0,[]⟩
    (.num 4 10 TR31.Binary.Compact0073.groups TR31.Binary.Compact0073.valid) (.num 3 10 TR31.Binary.Compact0012.groups TR31.Binary.Compact0012.valid))))) (.cut ⟨13,0,13,0,0,[]⟩
    (.cut ⟨12,0,1,0,0,[]⟩
    (.dual (.cut ⟨8,0,0,0,9,[]⟩
    (.num 5 10 TR31.Binary.Compact0164.groups TR31.Binary.Compact0164.valid) (.pro 24))) (.cut ⟨7,0,0,0,0,[]⟩
    (.num 5 10 TR31.Binary.Compact0128.groups TR31.Binary.Compact0128.valid) (.num 4 10 TR31.Binary.Compact0054.groups TR31.Binary.Compact0054.valid))) (.cut ⟨0,0,33,0,0,[]⟩
    (.pro 30) .bc))) (.cut ⟨17,0,45,0,0,[]⟩
    (.cut ⟨17,0,2,0,0,[]⟩
    (.cut ⟨12,2,1,0,0,[]⟩
    (.dual (.cut ⟨6,0,12,0,0,[]⟩
    (.num 5 10 TR31.Binary.Compact0142.groups TR31.Binary.Compact0142.valid) (.num 4 10 TR31.Binary.Compact0101.groups TR31.Binary.Compact0101.valid))) (.cut ⟨7,0,0,0,0,[]⟩
    (.num 5 10 TR31.Binary.Compact0127.groups TR31.Binary.Compact0127.valid) (.num 4 10 TR31.Binary.Compact0054.groups TR31.Binary.Compact0054.valid))) (.cut ⟨10,0,0,0,0,[]⟩
    (.cut ⟨7,0,0,0,0,[]⟩
    .bc (.pro 24)) (.cut ⟨3,0,6,0,0,[]⟩
    (.num 4 10 TR31.Binary.Compact0059.groups TR31.Binary.Compact0059.valid) (.num 3 10 TR31.Binary.Compact0019.groups TR31.Binary.Compact0019.valid)))) (.cut ⟨0,0,75,0,0,[]⟩
    (.pro 5) .bc)))
    (.dual (.cut ⟨23,0,100,0,0,[]⟩
    (.cut ⟨24,0,0,0,0,[]⟩
    (.cut ⟨18,2,0,0,0,[]⟩
    (.cut ⟨11,8,0,2,0,[]⟩
    (.dual (.cut ⟨2,0,32,0,0,[]⟩
    .bc (.num 4 10 TR31.Binary.Compact0105.groups TR31.Binary.Compact0105.valid))) (.cut ⟨6,0,0,0,0,[3]⟩
    (.num 5 10 TR31.Binary.Compact0108.groups TR31.Binary.Compact0108.valid) (.num 4 10 TR31.Binary.Compact0040.groups TR31.Binary.Compact0040.valid))) (.cut ⟨9,0,0,0,0,[]⟩
    (.cut ⟨0,11,12,0,0,[]⟩
    (.num 5 10 TR31.Binary.Compact0146.groups TR31.Binary.Compact0146.valid) .bc) (.cut ⟨2,0,6,0,0,[]⟩
    (.num 4 10 TR31.Binary.Compact0065.groups TR31.Binary.Compact0065.valid) (.num 3 10 TR31.Binary.Compact0005.groups TR31.Binary.Compact0005.valid)))) (.cut ⟨13,0,0,0,0,[]⟩
    (.cut ⟨0,10,31,0,0,[]⟩
    (.pro 6) .bc) (.cut ⟨3,0,10,0,0,[]⟩
    (.cut ⟨4,0,0,0,0,[]⟩
    (.num 4 10 TR31.Binary.Compact0066.groups TR31.Binary.Compact0066.valid) (.num 3 10 TR31.Binary.Compact0017.groups TR31.Binary.Compact0017.valid)) (.num 3 11 TR31.Binary.Compact0030.groups TR31.Binary.Compact0030.valid)))) (.cut ⟨0,0,113,0,21,[]⟩
    (.cut ⟨9,0,0,0,0,[6]⟩
    (.cut ⟨0,9,21,0,0,[]⟩
    (.pro 30) .bc) (.cut ⟨0,0,27,0,0,[]⟩
    (.cut ⟨2,0,5,0,0,[]⟩
    (.num 4 10 TR31.Binary.Compact0065.groups TR31.Binary.Compact0065.valid) (.num 3 10 TR31.Binary.Compact0003.groups TR31.Binary.Compact0003.valid)) .bc)) .bc))) := by decide +kernel

theorem r_7_16_178 (rules : Rules) (e : Extra Node.promoteCheck) (pr : Prior 7 16) : Goal 7 16 178 :=
  fastProve rules e (fun _ => pr) test_r_7_16_178

private theorem test_r_7_16_179 : fastRoot Node.promoteCheck 7 16 179 97 78 2
    ⟨7,15,97,78,0,0,[([127,191,223,239,247,251,253,254,319,351,367,375,379,381,382,415,431,439,443,445,446,463,471,475,477,478,575,607,623,631,635,637,638,671,799,911,919,923,925,926,1087,1119,1135,1143,1147,1149,1150,1183,1311,1423,1431,1435,1437,1438,2111,2143,2159,2167,2171,2173,2174,2207,2335,2447,2455,2459,2461,2462,4159,4191,4207,4215,4219,4221,4222,4255,4383,4495,4503,4507,4509,4510,8255,8287,8303,8311,8315,8317,8318,8351,8479,8591,8599,8603,8605,8606,16447,16479,16495,16503,16507,16509,16510,16543,16671,16783,16791,16795,16797,16798],1),([431,439,443,445,446,463,471,475,477,478,575,607,623,631,635,637,638,671,799,911,919,923,925,926,1087,1119,1135,1143,1147,1149,1150,1183,1311,1423,1431,1435,1437,1438,2111,2143,2159,2167,2171,2173,2174,2207,2335,2447,2455,2459,2461,2462,4159,4191,4207,4215,4219,4221,4222,4255,4383,4495,4503,4507,4509,4510,8255,8287,8303,8311,8315,8317,8318,8351,8479,8591,8599,8603,8605,8606,16447,16479,16495,16503,16507,16509,16510,16543,16671,16783,16791,16795,16797,16798],1)]⟩ ⟨9,15,78,97,0,0,[([32353,32354,32356,32360,32368,32417,32449,32480,32545,32577,32608,32641,32642,32644,32648,32656,32672,32704],2)]⟩
    (.cut ⟨50,6,0,2,0,[5,7]⟩
    (.cut ⟨31,14,0,0,0,[5,5]⟩
    (.dual (.cut ⟨0,0,109,0,0,[7,5]⟩
    (.cut ⟨3,0,30,0,0,[6]⟩
    (.dual (.cut ⟨7,0,0,0,0,[]⟩
    (.num 5 10 TR31.Binary.Compact0121.groups TR31.Binary.Compact0121.valid) (.num 4 10 TR31.Binary.Compact0069.groups TR31.Binary.Compact0069.valid))) (.cut ⟨0,0,31,0,6,[6]⟩
    (.pro 10) .bc)) (.cut ⟨0,0,54,0,31,[7]⟩
    .bc (.num 4 11 TR31.Binary.Compact0191.groups TR31.Binary.Compact0191.valid)))) (.cut ⟨12,0,16,0,0,[5,0]⟩
    (.cut ⟨12,0,0,0,0,[6]⟩
    (.dual (.cut ⟨7,0,6,0,0,[6]⟩
    (.num 5 10 TR31.Binary.Compact0151.groups TR31.Binary.Compact0151.valid) (.num 4 10 TR31.Binary.Compact0091.groups TR31.Binary.Compact0091.valid))) (.cut ⟨7,0,0,0,0,[]⟩
    (.num 5 10 TR31.Binary.Compact0109.groups TR31.Binary.Compact0109.valid) (.num 4 10 TR31.Binary.Compact0054.groups TR31.Binary.Compact0054.valid))) (.cut ⟨5,0,0,0,12,[0]⟩
    (.cut ⟨5,0,1,0,4,[5,4]⟩
    (.num 5 10 TR31.Binary.Compact0170.groups TR31.Binary.Compact0170.valid) (.num 4 10 TR31.Binary.Compact0056.groups TR31.Binary.Compact0056.valid)) (.pro 23)))) (.cut ⟨16,0,42,0,2,[5,7,4]⟩
    (.cut ⟨17,0,0,0,0,[5,7,5]⟩
    (.cut ⟨12,0,3,0,0,[7]⟩
    (.dual (.cut ⟨5,0,16,0,0,[7]⟩
    (.num 5 10 TR31.Binary.Compact0143.groups TR31.Binary.Compact0143.valid) (.num 4 10 TR31.Binary.Compact0082.groups TR31.Binary.Compact0082.valid))) (.cut ⟨7,0,0,0,0,[]⟩
    (.num 5 10 TR31.Binary.Compact0119.groups TR31.Binary.Compact0119.valid) (.num 4 10 TR31.Binary.Compact0054.groups TR31.Binary.Compact0054.valid))) (.cut ⟨10,0,0,0,0,[]⟩
    (.cut ⟨7,0,0,0,0,[]⟩
    .bc (.pro 24)) (.cut ⟨3,0,6,0,0,[]⟩
    (.num 4 10 TR31.Binary.Compact0059.groups TR31.Binary.Compact0059.valid) (.num 3 10 TR31.Binary.Compact0019.groups TR31.Binary.Compact0019.valid)))) (.cut ⟨12,0,0,0,0,[0,0]⟩
    (.cut ⟨0,0,43,0,15,[]⟩
    (.cut ⟨0,7,3,0,0,[4]⟩
    (.num 5 10 TR31.Binary.Compact0162.groups TR31.Binary.Compact0162.valid) .bc) .bc) (.cut ⟨2,0,3,0,0,[0,0]⟩
    (.cut ⟨4,0,1,0,0,[]⟩
    (.num 4 10 TR31.Binary.Compact0074.groups TR31.Binary.Compact0074.valid) (.num 3 10 TR31.Binary.Compact0018.groups TR31.Binary.Compact0018.valid)) (.num 3 11 TR31.Binary.Compact0028.groups TR31.Binary.Compact0028.valid)))))
    (.dual (.cut ⟨25,0,86,0,2,[5]⟩
    (.cut ⟨23,0,6,0,0,[5,6]⟩
    (.cut ⟨18,0,3,0,0,[]⟩
    (.cut ⟨12,4,0,2,0,[]⟩
    (.dual (.cut ⟨0,0,38,0,14,[]⟩
    (.num 5 10 TR31.Binary.Compact0110.groups TR31.Binary.Compact0110.valid) .bc)) (.pro 12)) (.cut ⟨10,0,0,0,0,[]⟩
    (.cut ⟨8,0,0,0,0,[]⟩
    .bc (.pro 24)) (.cut ⟨4,0,2,0,0,[]⟩
    (.num 4 10 TR31.Binary.Compact0081.groups TR31.Binary.Compact0081.valid) (.num 3 10 TR31.Binary.Compact0020.groups TR31.Binary.Compact0020.valid)))) (.cut ⟨9,0,0,0,16,[0]⟩
    (.cut ⟨7,0,0,0,1,[4,5]⟩
    (.cut ⟨7,2,0,0,0,[4]⟩
    (.num 5 10 TR31.Binary.Compact0178.groups TR31.Binary.Compact0178.valid) (.num 4 10 TR31.Binary.Compact0048.groups TR31.Binary.Compact0048.valid)) (.cut ⟨0,0,20,0,0,[]⟩
    (.num 4 10 TR31.Binary.Compact0042.groups TR31.Binary.Compact0042.valid) .bc)) (.pro 32))) (.cut ⟨18,0,0,0,2,[0]⟩
    (.cut ⟨0,0,82,0,20,[4,6]⟩
    (.cut ⟨0,3,15,0,0,[4,5]⟩
    (.cut ⟨7,2,0,1,0,[]⟩
    (.num 5 10 TR31.Binary.Compact0150.groups TR31.Binary.Compact0150.valid) (.pro 12)) .bc) .bc) (.cut ⟨5,0,6,0,0,[]⟩
    (.cut ⟨5,0,0,0,0,[]⟩
    (.cut ⟨0,10,3,4,0,[]⟩
    (.pro 24) (.num 3 10 TR31.Binary.Compact0021.groups TR31.Binary.Compact0021.valid)) (.cut ⟨0,0,8,0,0,[]⟩
    (.pro 21) .bc)) (.cut ⟨0,0,12,0,0,[]⟩
    (.cut ⟨0,0,7,0,0,[]⟩
    (.pro 21) .bc) .bc))))) := by decide +kernel

theorem r_7_16_179 (rules : Rules) (e : Extra Node.promoteCheck) (pr : Prior 7 16) : Goal 7 16 179 :=
  fastProve rules e (fun _ => pr) test_r_7_16_179

end TR31.Forest.Compact
