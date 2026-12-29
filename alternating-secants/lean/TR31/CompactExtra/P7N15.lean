module
public import TR31.CompactExtra.Block000
public import TR31.CompactExtra.Block027
public import TR31.CompactExtra.Block045
public import TR31.CompactExtra.Block062
public import TR31.Forest
public import TR31.ForestFast
public import TR31.NodePromoteCheck

/- Emitted by code/orbit/forest.py. -/
@[expose] public section
namespace TR31.Forest.CompactExtra
set_option maxRecDepth 85000
set_option maxHeartbeats 150000000
set_option Elab.async false

private theorem test_r_7_15_112 : fastRoot Node.promoteCheck 7 15 112 60 52 0
    ⟨7,14,60,52,0,0,[]⟩ ⟨8,14,52,60,0,0,[]⟩
    (.cut ⟨34,1,0,0,0,[]⟩
    (.dual (.cut ⟨6,0,76,0,0,[]⟩
    (.cut ⟨9,0,6,0,0,[]⟩
    (.dual (.cut ⟨7,0,0,0,2,[]⟩
    (.num 5 10 TR31.Binary.CompactExtra0069.groups TR31.Binary.CompactExtra0069.valid) (.num 4 10 TR31.Binary.CompactExtra0025.groups TR31.Binary.CompactExtra0025.valid))) (.cut ⟨0,0,17,0,0,[]⟩
    (.pro 25) .bc)) (.cut ⟨6,0,31,0,1,[]⟩
    (.cut ⟨0,0,34,0,0,[4]⟩
    .bc .bc) (.cut ⟨0,0,23,0,3,[]⟩
    (.num 4 10 TR31.Binary.CompactExtra0024.groups TR31.Binary.CompactExtra0024.valid) (.cut ⟨0,0,10,0,2,[]⟩
    (.cut ⟨0,0,6,0,0,[4]⟩
    .bc .bc) .bc))))) (.cut ⟨13,0,23,0,0,[]⟩
    (.cut ⟨12,0,0,0,0,[]⟩
    (.dual (.cut ⟨8,0,0,0,0,[]⟩
    (.num 5 10 TR31.Binary.CompactExtra0066.groups TR31.Binary.CompactExtra0066.valid) (.num 4 10 TR31.Binary.CompactExtra0034.groups TR31.Binary.CompactExtra0034.valid))) (.cut ⟨7,0,0,0,0,[]⟩
    (.num 5 10 TR31.Binary.CompactExtra0060.groups TR31.Binary.CompactExtra0060.valid) (.num 4 10 TR31.Binary.CompactExtra0029.groups TR31.Binary.CompactExtra0029.valid))) (.cut ⟨0,0,44,0,0,[]⟩
    (.pro 30) .bc)))
    (.dual (.cut ⟨17,0,58,0,0,[]⟩
    (.cut ⟨17,0,0,0,0,[]⟩
    (.cut ⟨12,1,2,0,0,[]⟩
    (.dual (.cut ⟨6,0,12,0,0,[]⟩
    (.num 5 10 TR31.Binary.CompactExtra0061.groups TR31.Binary.CompactExtra0061.valid) (.num 4 10 TR31.Binary.CompactExtra0049.groups TR31.Binary.CompactExtra0049.valid))) (.cut ⟨7,0,0,0,0,[]⟩
    (.num 5 10 TR31.Binary.CompactExtra0059.groups TR31.Binary.CompactExtra0059.valid) (.num 4 10 TR31.Binary.CompactExtra0029.groups TR31.Binary.CompactExtra0029.valid))) (.cut ⟨10,0,0,0,0,[]⟩
    (.cut ⟨7,0,0,0,0,[]⟩
    .bc (.pro 24)) (.cut ⟨3,0,6,0,0,[]⟩
    (.num 4 10 TR31.Binary.CompactExtra0030.groups TR31.Binary.CompactExtra0030.valid) (.num 3 10 TR31.Binary.CompactExtra0013.groups TR31.Binary.CompactExtra0013.valid)))) (.cut ⟨0,0,75,0,3,[]⟩
    (.cut ⟨9,0,0,0,0,[5]⟩
    (.cut ⟨8,0,0,0,0,[]⟩
    .bc (.pro 24)) (.cut ⟨2,0,9,0,0,[]⟩
    (.num 4 10 TR31.Binary.CompactExtra0027.groups TR31.Binary.CompactExtra0027.valid) (.num 3 10 TR31.Binary.CompactExtra0009.groups TR31.Binary.CompactExtra0009.valid))) .bc))) := by decide +kernel

theorem r_7_15_112 (rules : Rules) (e : Extra Node.promoteCheck) (pr : Prior 7 15) : Goal 7 15 112 :=
  fastProve rules e (fun _ => pr) test_r_7_15_112

private theorem test_r_7_15_113 : fastRoot Node.promoteCheck 7 15 113 47 52 7
    ⟨7,14,47,52,0,0,[([127,191,223,239,247,251,253,254,319,351,367,375,379,381,382,415,431,439,443,445,446,463,471,475,477,478,575,607,623,631,635,637,638,671,799,911,919,923,925,926,1087,1119,1135,1143,1147,1149,1150,1183,1311,1423,1431,1435,1437,1438,2111,2143,2159,2167,2171,2173,2174,2207,2335,2447,2455,2459,2461,2462,4159,4191,4207,4215,4219,4221,4222,4255,4383,4495,4503,4507,4509,4510,8255,8287,8303,8311,8315,8317,8318,8351,8479,8591,8599,8603,8605,8606],6),([253,254,319,351,367,375,379,381,382,415,431,439,443,445,446,463,471,475,477,478,575,607,623,631,635,637,638,671,799,911,919,923,925,926,1087,1119,1135,1143,1147,1149,1150,1183,1311,1423,1431,1435,1437,1438,2111,2143,2159,2167,2171,2173,2174,2207,2335,2447,2455,2459,2461,2462,4159,4191,4207,4215,4219,4221,4222,4255,4383,4495,4503,4507,4509,4510,8255,8287,8303,8311,8315,8317,8318,8351,8479,8591,8599,8603,8605,8606],1)]⟩ ⟨8,14,52,47,0,0,[([15969,15970,15972,15976,15984,16033,16065,16096,16161,16193,16224,16257,16258,16260,16264,16272,16288,16320],7)]⟩
    (.cut ⟨25,15,0,1,0,[5,5]⟩
    (.dual (.cut ⟨3,0,53,0,0,[5,5]⟩
    (.cut ⟨8,0,9,0,0,[5,5]⟩
    (.dual (.cut ⟨7,0,0,0,0,[0]⟩
    (.num 5 10 TR31.Binary.CompactExtra0065.groups TR31.Binary.CompactExtra0065.valid) (.num 4 10 TR31.Binary.CompactExtra0028.groups TR31.Binary.CompactExtra0028.valid))) (.cut ⟨8,0,0,0,0,[]⟩
    .bc (.pro 24))) (.cut ⟨3,0,1,0,35,[7]⟩
    (.cut ⟨0,4,0,0,0,[4]⟩
    (.num 5 10 TR31.Binary.CompactExtra0071.groups TR31.Binary.CompactExtra0071.valid) (.num 4 10 TR31.Binary.CompactExtra0032.groups TR31.Binary.CompactExtra0032.valid)) (.pro 4)))) (.cut ⟨7,0,21,0,0,[5,5,4]⟩
    (.cut ⟨11,0,0,0,0,[5,5]⟩
    (.dual (.cut ⟨7,0,6,0,0,[]⟩
    (.num 5 10 TR31.Binary.CompactExtra0064.groups TR31.Binary.CompactExtra0064.valid) (.num 4 10 TR31.Binary.CompactExtra0035.groups TR31.Binary.CompactExtra0035.valid))) (.cut ⟨7,0,0,0,0,[0]⟩
    (.num 5 10 TR31.Binary.CompactExtra0058.groups TR31.Binary.CompactExtra0058.valid) (.num 4 10 TR31.Binary.CompactExtra0028.groups TR31.Binary.CompactExtra0028.valid))) (.cut ⟨3,0,0,0,0,[0,0]⟩
    (.cut ⟨0,0,30,0,2,[]⟩
    (.num 5 10 TR31.Binary.CompactExtra0057.groups TR31.Binary.CompactExtra0057.valid) .bc) (.cut ⟨3,0,1,0,0,[10,10]⟩
    (.num 4 10 TR31.Binary.CompactExtra0038.groups TR31.Binary.CompactExtra0038.valid) (.num 3 10 TR31.Binary.CompactExtra0004.groups TR31.Binary.CompactExtra0004.valid)))))
    (.dual (.cut ⟨19,0,42,0,2,[5]⟩
    (.cut ⟨17,0,0,0,0,[5,5]⟩
    (.cut ⟨11,0,8,0,0,[]⟩
    (.dual (.cut ⟨0,0,33,0,7,[]⟩
    (.num 5 10 TR31.Binary.CompactExtra0056.groups TR31.Binary.CompactExtra0056.valid) .bc)) (.cut ⟨7,0,0,0,0,[]⟩
    (.num 5 10 TR31.Binary.CompactExtra0058.groups TR31.Binary.CompactExtra0058.valid) (.num 4 10 TR31.Binary.CompactExtra0025.groups TR31.Binary.CompactExtra0025.valid))) (.cut ⟨9,0,0,0,0,[0]⟩
    (.cut ⟨0,9,16,0,1,[4]⟩
    (.pro 10) .bc) (.cut ⟨2,0,5,0,0,[]⟩
    (.num 4 10 TR31.Binary.CompactExtra0033.groups TR31.Binary.CompactExtra0033.valid) (.num 3 10 TR31.Binary.CompactExtra0001.groups TR31.Binary.CompactExtra0001.valid)))) (.cut ⟨0,0,73,0,0,[0]⟩
    (.pro 5) (.cut ⟨0,0,35,0,25,[]⟩
    .bc .bc)))) := by decide +kernel

theorem r_7_15_113 (rules : Rules) (e : Extra Node.promoteCheck) (pr : Prior 7 15) : Goal 7 15 113 :=
  fastProve rules e (fun _ => pr) test_r_7_15_113

end TR31.Forest.CompactExtra
