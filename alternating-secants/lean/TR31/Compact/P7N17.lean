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

private theorem test_r_7_17_273 : fastRoot Node.promoteCheck 7 17 273 161 112 0
    ⟨7,16,161,112,0,0,[]⟩ ⟨10,16,112,161,0,0,[]⟩
    (.cut ⟨78,1,0,0,0,[]⟩
    (.cut ⟨50,17,0,3,0,[]⟩
    (.cut ⟨0,180,0,0,0,[]⟩
    (.dual (.cut ⟨12,0,39,0,0,[]⟩
    (.cut ⟨11,0,2,0,0,[]⟩
    (.dual (.cut ⟨7,0,1,0,7,[]⟩
    (.num 5 10 TR31.Binary.Compact0169.groups TR31.Binary.Compact0169.valid) (.num 4 10 TR31.Binary.Compact0050.groups TR31.Binary.Compact0050.valid))) (.cut ⟨7,0,0,0,0,[]⟩
    (.num 5 10 TR31.Binary.Compact0114.groups TR31.Binary.Compact0114.valid) (.num 4 10 TR31.Binary.Compact0050.groups TR31.Binary.Compact0050.valid))) (.cut ⟨11,0,0,0,6,[]⟩
    (.cut ⟨1,4,24,0,0,[4]⟩
    (.num 5 10 TR31.Binary.Compact0132.groups TR31.Binary.Compact0132.valid) (.num 4 10 TR31.Binary.Compact0064.groups TR31.Binary.Compact0064.valid)) (.cut ⟨4,0,0,0,0,[]⟩
    (.num 4 10 TR31.Binary.Compact0080.groups TR31.Binary.Compact0080.valid) (.num 3 10 TR31.Binary.Compact0018.groups TR31.Binary.Compact0018.valid))))) .bc) (.cut ⟨17,0,33,0,0,[4]⟩
    (.cut ⟨18,0,0,0,0,[]⟩
    (.cut ⟨12,0,0,0,0,[]⟩
    (.dual (.cut ⟨3,0,27,0,0,[]⟩
    .bc (.num 4 10 TR31.Binary.Compact0104.groups TR31.Binary.Compact0104.valid))) (.cut ⟨7,0,0,0,0,[]⟩
    (.num 5 10 TR31.Binary.Compact0044.groups TR31.Binary.Compact0044.valid) (.num 4 10 TR31.Binary.Compact0054.groups TR31.Binary.Compact0054.valid))) (.cut ⟨10,0,0,0,0,[]⟩
    (.cut ⟨8,0,0,0,0,[]⟩
    .bc (.pro 24)) (.cut ⟨4,0,2,0,0,[]⟩
    (.num 4 10 TR31.Binary.Compact0081.groups TR31.Binary.Compact0081.valid) (.num 3 10 TR31.Binary.Compact0020.groups TR31.Binary.Compact0020.valid)))) (.cut ⟨0,0,66,0,0,[]⟩
    (.pro 7) .bc))) (.cut ⟨23,0,82,0,0,[]⟩
    (.cut ⟨26,0,0,0,0,[]⟩
    (.cut ⟨17,0,0,0,0,[]⟩
    (.cut ⟨12,4,0,2,0,[]⟩
    (.dual (.cut ⟨0,0,38,0,14,[]⟩
    (.num 5 10 TR31.Binary.Compact0111.groups TR31.Binary.Compact0111.valid) .bc)) (.pro 12)) (.cut ⟨10,0,0,0,0,[]⟩
    (.cut ⟨7,0,0,0,0,[]⟩
    .bc (.pro 24)) (.cut ⟨3,0,6,0,0,[]⟩
    (.num 4 10 TR31.Binary.Compact0059.groups TR31.Binary.Compact0059.valid) (.num 3 10 TR31.Binary.Compact0019.groups TR31.Binary.Compact0019.valid)))) (.cut ⟨13,0,0,0,0,[]⟩
    (.cut ⟨0,9,29,0,0,[]⟩
    (.cut ⟨7,0,0,0,0,[]⟩
    (.num 5 10 TR31.Binary.Compact0120.groups TR31.Binary.Compact0120.valid) (.num 4 10 TR31.Binary.Compact0069.groups TR31.Binary.Compact0069.valid)) .bc) (.cut ⟨4,0,7,0,0,[]⟩
    (.cut ⟨3,0,5,0,0,[]⟩
    (.num 4 10 TR31.Binary.Compact0066.groups TR31.Binary.Compact0066.valid) (.num 3 10 TR31.Binary.Compact0016.groups TR31.Binary.Compact0016.valid)) (.num 3 11 TR31.Binary.Compact0032.groups TR31.Binary.Compact0032.valid)))) (.cut ⟨14,0,0,0,30,[]⟩
    (.cut ⟨0,0,55,0,11,[6]⟩
    (.cut ⟨0,2,30,0,0,[5]⟩
    (.cut ⟨0,12,11,0,0,[]⟩
    (.pro 25) .bc) .bc) .bc) (.pro 36))))
    (.dual (.cut ⟨30,0,161,0,0,[]⟩
    (.cut ⟨35,0,0,0,0,[]⟩
    (.cut ⟨24,0,0,0,0,[]⟩
    (.cut ⟨17,6,0,0,0,[]⟩
    (.cut ⟨0,54,0,0,0,[]⟩
    (.dual (.cut ⟨6,0,12,0,0,[]⟩
    (.num 5 10 TR31.Binary.Compact0152.groups TR31.Binary.Compact0152.valid) (.num 4 10 TR31.Binary.Compact0101.groups TR31.Binary.Compact0101.valid))) .bc) (.cut ⟨9,0,0,0,0,[]⟩
    (.cut ⟨0,15,6,0,0,[]⟩
    (.pro 25) .bc) (.cut ⟨2,0,5,0,0,[]⟩
    (.num 4 10 TR31.Binary.Compact0065.groups TR31.Binary.Compact0065.valid) (.num 3 10 TR31.Binary.Compact0003.groups TR31.Binary.Compact0003.valid)))) (.cut ⟨8,0,0,0,0,[]⟩
    (.cut ⟨10,0,0,0,0,[]⟩
    (.cut ⟨6,4,0,2,8,[]⟩
    (.num 5 10 TR31.Binary.Compact0167.groups TR31.Binary.Compact0167.valid) (.pro 12)) (.cut ⟨3,0,4,0,0,[]⟩
    (.num 4 10 TR31.Binary.Compact0073.groups TR31.Binary.Compact0073.valid) (.num 3 10 TR31.Binary.Compact0016.groups TR31.Binary.Compact0016.valid))) (.pro 32))) (.cut ⟨16,0,0,0,0,[]⟩
    (.cut ⟨0,16,42,0,2,[]⟩
    (.pro 5) .bc) (.cut ⟨3,0,14,0,0,[]⟩
    (.cut ⟨4,0,3,0,0,[]⟩
    (.cut ⟨4,0,1,0,0,[]⟩
    (.num 4 10 TR31.Binary.Compact0077.groups TR31.Binary.Compact0077.valid) (.num 3 10 TR31.Binary.Compact0017.groups TR31.Binary.Compact0017.valid)) (.num 3 11 TR31.Binary.Compact0027.groups TR31.Binary.Compact0027.valid)) (.num 3 12 TR31.Binary.Compact0046.groups TR31.Binary.Compact0046.valid)))) (.cut ⟨0,0,159,0,41,[]⟩
    (.cut ⟨6,0,2,0,0,[7]⟩
    (.cut ⟨13,0,0,0,2,[]⟩
    (.cut ⟨10,0,0,0,6,[5]⟩
    (.cut ⟨1,1,24,0,0,[4]⟩
    (.num 5 10 TR31.Binary.Compact0131.groups TR31.Binary.Compact0131.valid) (.num 4 10 TR31.Binary.Compact0039.groups TR31.Binary.Compact0039.valid)) (.cut ⟨3,0,1,0,0,[]⟩
    (.num 4 10 TR31.Binary.Compact0073.groups TR31.Binary.Compact0073.valid) (.num 3 10 TR31.Binary.Compact0007.groups TR31.Binary.Compact0007.valid))) (.cut ⟨3,0,10,0,0,[]⟩
    (.cut ⟨4,0,0,0,0,[]⟩
    (.num 4 10 TR31.Binary.Compact0066.groups TR31.Binary.Compact0066.valid) (.num 3 10 TR31.Binary.Compact0017.groups TR31.Binary.Compact0017.valid)) (.num 3 11 TR31.Binary.Compact0030.groups TR31.Binary.Compact0030.valid))) (.pro 36)) .bc))) := by decide +kernel

theorem r_7_17_273 (rules : Rules) (e : Extra Node.promoteCheck) (pr : Prior 7 17) : Goal 7 17 273 :=
  fastProve rules e (fun _ => pr) test_r_7_17_273

private theorem test_r_7_17_274 : fastRoot Node.promoteCheck 7 17 274 140 112 11
    ⟨7,16,140,112,0,0,[([127,191,223,239,247,251,253,254,319,351,367,375,379,381,382,415,431,439,443,445,446,463,471,475,477,478,575,607,623,631,635,637,638,671,799,911,919,923,925,926,1087,1119,1135,1143,1147,1149,1150,1183,1311,1423,1431,1435,1437,1438,2111,2143,2159,2167,2171,2173,2174,2207,2335,2447,2455,2459,2461,2462,4159,4191,4207,4215,4219,4221,4222,4255,4383,4495,4503,4507,4509,4510,8255,8287,8303,8311,8315,8317,8318,8351,8479,8591,8599,8603,8605,8606,16447,16479,16495,16503,16507,16509,16510,16543,16671,16783,16791,16795,16797,16798,32831,32863,32879,32887,32891,32893,32894,32927,33055,33167,33175,33179,33181,33182],10),([247,251,253,254,319,351,367,375,379,381,382,415,431,439,443,445,446,463,471,475,477,478,575,607,623,631,635,637,638,671,799,911,919,923,925,926,1087,1119,1135,1143,1147,1149,1150,1183,1311,1423,1431,1435,1437,1438,2111,2143,2159,2167,2171,2173,2174,2207,2335,2447,2455,2459,2461,2462,4159,4191,4207,4215,4219,4221,4222,4255,4383,4495,4503,4507,4509,4510,8255,8287,8303,8311,8315,8317,8318,8351,8479,8591,8599,8603,8605,8606,16447,16479,16495,16503,16507,16509,16510,16543,16671,16783,16791,16795,16797,16798,32831,32863,32879,32887,32891,32893,32894,32927,33055,33167,33175,33179,33181,33182],1)]⟩ ⟨10,16,112,140,0,0,[([65121,65122,65124,65128,65136,65185,65217,65248,65313,65345,65376,65409,65410,65412,65416,65424,65440,65472],10),([65124,65128,65136,65185,65217,65248,65313,65345,65376,65409,65410,65412,65416,65424,65440,65472],1)]⟩
    (.cut ⟨66,10,0,5,0,[5,8]⟩
    (.cut ⟨48,14,0,0,0,[5,5]⟩
    (.cut ⟨21,20,0,1,0,[0,5]⟩
    (.dual (.cut ⟨0,0,122,0,27,[]⟩
    (.cut ⟨0,0,25,0,0,[4]⟩
    (.dual (.cut ⟨5,6,0,3,0,[]⟩
    (.num 5 10 TR31.Binary.Compact0137.groups TR31.Binary.Compact0137.valid) (.pro 12))) .bc) .bc)) (.cut ⟨3,0,2,0,0,[0,6,4]⟩
    (.cut ⟨12,0,3,0,0,[6]⟩
    (.dual (.cut ⟨6,0,11,0,0,[6]⟩
    (.num 5 10 TR31.Binary.Compact0142.groups TR31.Binary.Compact0142.valid) (.num 4 10 TR31.Binary.Compact0093.groups TR31.Binary.Compact0093.valid))) (.cut ⟨7,0,0,0,0,[]⟩
    (.num 5 10 TR31.Binary.Compact0128.groups TR31.Binary.Compact0128.valid) (.num 4 10 TR31.Binary.Compact0054.groups TR31.Binary.Compact0054.valid))) (.pro 35))) (.cut ⟨17,0,23,0,0,[5,0]⟩
    (.cut ⟨18,0,0,0,0,[]⟩
    (.cut ⟨12,1,3,0,0,[]⟩
    (.dual (.cut ⟨1,0,36,0,0,[]⟩
    .bc (.num 4 10 TR31.Binary.Compact0071.groups TR31.Binary.Compact0071.valid))) (.cut ⟨7,0,0,0,0,[]⟩
    (.num 5 10 TR31.Binary.Compact0062.groups TR31.Binary.Compact0062.valid) (.num 4 10 TR31.Binary.Compact0054.groups TR31.Binary.Compact0054.valid))) (.cut ⟨10,0,0,0,0,[]⟩
    (.cut ⟨8,0,0,0,0,[]⟩
    .bc (.pro 24)) (.cut ⟨4,0,2,0,0,[]⟩
    (.num 4 10 TR31.Binary.Compact0081.groups TR31.Binary.Compact0081.valid) (.num 3 10 TR31.Binary.Compact0020.groups TR31.Binary.Compact0020.valid)))) (.cut ⟨8,0,0,0,0,[0]⟩
    (.cut ⟨9,4,0,2,22,[]⟩
    (.cut ⟨0,0,17,0,0,[4]⟩
    (.num 5 10 TR31.Binary.Compact0139.groups TR31.Binary.Compact0139.valid) (.num 4 10 TR31.Binary.Compact0052.groups TR31.Binary.Compact0052.valid)) (.pro 14)) (.pro 29)))) (.cut ⟨13,0,74,0,0,[5,7,4]⟩
    (.cut ⟨23,0,0,0,0,[5]⟩
    (.cut ⟨18,3,0,1,0,[]⟩
    (.cut ⟨12,4,0,2,0,[]⟩
    (.dual (.cut ⟨0,0,38,0,14,[]⟩
    (.num 5 10 TR31.Binary.Compact0090.groups TR31.Binary.Compact0090.valid) .bc)) (.pro 12)) (.cut ⟨9,0,0,0,0,[3]⟩
    (.cut ⟨0,11,12,0,0,[]⟩
    (.pro 25) .bc) (.cut ⟨2,0,8,0,0,[]⟩
    (.num 4 10 TR31.Binary.Compact0059.groups TR31.Binary.Compact0059.valid) (.num 3 10 TR31.Binary.Compact0010.groups TR31.Binary.Compact0010.valid)))) (.cut ⟨13,0,0,0,0,[]⟩
    (.cut ⟨10,0,0,0,0,[]⟩
    .bc (.pro 28)) (.cut ⟨3,0,9,0,0,[]⟩
    (.cut ⟨4,0,0,0,0,[]⟩
    (.num 4 10 TR31.Binary.Compact0066.groups TR31.Binary.Compact0066.valid) (.num 3 10 TR31.Binary.Compact0017.groups TR31.Binary.Compact0017.valid)) (.num 3 11 TR31.Binary.Compact0029.groups TR31.Binary.Compact0029.valid)))) (.cut ⟨3,0,0,0,56,[0]⟩
    (.cut ⟨5,0,0,0,6,[6]⟩
    (.cut ⟨0,0,50,0,1,[5]⟩
    (.cut ⟨5,2,1,1,0,[4]⟩
    (.num 5 10 TR31.Binary.Compact0149.groups TR31.Binary.Compact0149.valid) (.pro 4)) .bc) (.cut ⟨0,0,30,0,0,[]⟩
    (.num 4 11 TR31.Binary.Compact0192.groups TR31.Binary.Compact0192.valid) .bc)) (.pro 36))))
    (.dual (.cut ⟨33,0,126,0,2,[5,5]⟩
    (.cut ⟨32,0,9,0,0,[5,5,7]⟩
    (.cut ⟨24,0,13,0,0,[2]⟩
    (.cut ⟨17,6,0,0,0,[]⟩
    (.cut ⟨0,54,0,0,0,[]⟩
    (.dual (.cut ⟨6,0,12,0,0,[]⟩
    (.num 5 10 TR31.Binary.Compact0152.groups TR31.Binary.Compact0152.valid) (.num 4 10 TR31.Binary.Compact0101.groups TR31.Binary.Compact0101.valid))) .bc) (.cut ⟨9,0,0,0,0,[]⟩
    (.cut ⟨0,15,6,0,0,[]⟩
    (.pro 25) .bc) (.cut ⟨2,0,5,0,0,[]⟩
    (.num 4 10 TR31.Binary.Compact0065.groups TR31.Binary.Compact0065.valid) (.num 3 10 TR31.Binary.Compact0003.groups TR31.Binary.Compact0003.valid)))) (.cut ⟨13,0,0,0,0,[2]⟩
    (.cut ⟨10,0,0,0,0,[]⟩
    (.cut ⟨0,0,25,0,3,[]⟩
    (.num 5 10 TR31.Binary.Compact0129.groups TR31.Binary.Compact0129.valid) .bc) (.pro 4)) (.cut ⟨3,0,10,0,0,[2]⟩
    (.cut ⟨4,0,0,0,0,[]⟩
    (.num 4 10 TR31.Binary.Compact0066.groups TR31.Binary.Compact0066.valid) (.num 3 10 TR31.Binary.Compact0017.groups TR31.Binary.Compact0017.valid)) (.num 3 11 TR31.Binary.Compact0031.groups TR31.Binary.Compact0031.valid)))) (.cut ⟨12,0,0,0,11,[0]⟩
    (.cut ⟨11,0,0,0,9,[4,6]⟩
    (.cut ⟨9,0,0,0,0,[5]⟩
    (.cut ⟨0,0,34,0,0,[]⟩
    .bc .bc) (.cut ⟨2,0,6,0,0,[]⟩
    (.num 4 10 TR31.Binary.Compact0065.groups TR31.Binary.Compact0065.valid) (.num 3 10 TR31.Binary.Compact0005.groups TR31.Binary.Compact0005.valid))) (.cut ⟨1,0,20,0,0,[]⟩
    (.pro 7) (.cut ⟨0,0,12,0,0,[]⟩
    (.cut ⟨0,0,9,0,0,[]⟩
    (.cut ⟨0,0,7,0,0,[]⟩
    (.cut ⟨0,0,2,0,0,[]⟩
    .bc .bc) .bc) .bc) .bc))) (.pro 36))) (.cut ⟨0,0,151,0,24,[0]⟩
    (.cut ⟨8,0,2,0,2,[4,7]⟩
    (.cut ⟨12,0,0,0,3,[4,6]⟩
    (.cut ⟨9,0,0,0,3,[5]⟩
    (.cut ⟨4,1,12,0,0,[4]⟩
    (.num 5 10 TR31.Binary.Compact0148.groups TR31.Binary.Compact0148.valid) (.num 4 10 TR31.Binary.Compact0038.groups TR31.Binary.Compact0038.valid)) (.num 4 11 TR31.Binary.Compact0190.groups TR31.Binary.Compact0190.valid)) (.cut ⟨2,0,13,0,0,[]⟩
    (.cut ⟨4,0,0,0,0,[]⟩
    (.num 4 10 TR31.Binary.Compact0061.groups TR31.Binary.Compact0061.valid) (.num 3 10 TR31.Binary.Compact0017.groups TR31.Binary.Compact0017.valid)) (.num 3 11 TR31.Binary.Compact0025.groups TR31.Binary.Compact0025.valid))) (.pro 36)) .bc))) := by decide +kernel

theorem r_7_17_274 (rules : Rules) (e : Extra Node.promoteCheck) (pr : Prior 7 17) : Goal 7 17 274 :=
  fastProve rules e (fun _ => pr) test_r_7_17_274

end TR31.Forest.Compact
