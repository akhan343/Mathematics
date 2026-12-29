module
public import TR31.Forest
public import TR31.ForestFast
public import TR31.MiddleFive.Block000
public import TR31.MiddleFive.Block010
public import TR31.MiddleFive.Block020
public import TR31.MiddleFive.Block030
public import TR31.MiddleFive.Block040
public import TR31.MiddleFive.Block050
public import TR31.MiddleFive.Block060
public import TR31.MiddleFive.Block070
public import TR31.NodePromoteCheck

/- Emitted by code/orbit/forest.py. -/
@[expose] public section
namespace TR31.Forest.MiddleFive
set_option maxRecDepth 85000
set_option maxHeartbeats 150000000
set_option Elab.async false

private theorem test_r_5_21_251 : fastRoot Node.promoteCheck 5 21 251 176 59 8
    ⟨5,20,176,59,0,0,[([31,47,55,59,61,62,79,87,91,93,94,103,107,109,110,115,117,118,143,151,155,157,158,167,199,227,229,230,271,279,283,285,286,295,327,355,357,358,527,535,539,541,542,551,583,611,613,614,1039,1047,1051,1053,1054,1063,1095,1123,1125,1126,2063,2071,2075,2077,2078,2087,2119,2147,2149,2150,4111,4119,4123,4125,4126,4135,4167,4195,4197,4198,8207,8215,8219,8221,8222,8231,8263,8291,8293,8294,16399,16407,16411,16413,16414,16423,16455,16483,16485,16486,32783,32791,32795,32797,32798,32807,32839,32867,32869,32870,65551,65559,65563,65565,65566,65575,65607,65635,65637,65638,131087,131095,131099,131101,131102,131111,131143,131171,131173,131174,262159,262167,262171,262173,262174,262183,262215,262243,262245,262246,524303,524311,524315,524317,524318,524327,524359,524387,524389,524390],8)]⟩ ⟨16,20,59,176,0,0,[([1048473,1048474,1048476,1048489,1048497,1048504,1048521,1048529,1048536,1048545,1048546,1048548,1048552,1048560],8)]⟩
    (.cut ⟨42,5,0,2,0,[3]⟩
    (.cut ⟨39,9,0,4,0,[3]⟩
    (.cut ⟨25,12,0,1,0,[0]⟩
    (.cut ⟨30,0,0,0,0,[]⟩
    (.cut ⟨0,90,0,6,0,[]⟩
    (.cut ⟨18,6,0,0,0,[]⟩
    (.cut ⟨13,10,0,0,0,[]⟩
    (.cut ⟨9,12,0,0,0,[]⟩
    (.cut ⟨0,33,0,0,0,[]⟩
    (.cut ⟨0,24,0,0,0,[]⟩
    (.num 5 10 TR31.Binary.Middle0071.groups TR31.Binary.Middle0071.valid) .bc) .bc) (.cut ⟨0,11,0,0,0,[]⟩
    (.pro 7) .bc)) (.cut ⟨0,10,9,0,0,[]⟩
    (.pro 32) .bc)) (.cut ⟨0,6,22,0,0,[]⟩
    (.pro 36) .bc)) .bc) (.cut ⟨1,0,40,0,0,[]⟩
    (.pro 11) .bc)) (.cut ⟨0,0,1,0,0,[0,2]⟩
    (.cut ⟨2,0,67,0,0,[]⟩
    (.cut ⟨0,16,2,0,0,[]⟩
    (.cut ⟨7,0,0,0,0,[]⟩
    (.cut ⟨6,0,0,0,0,[]⟩
    (.cut ⟨5,0,0,0,0,[]⟩
    (.cut ⟨2,6,0,1,0,[]⟩
    (.num 4 10 TR31.Binary.Middle0055.groups TR31.Binary.Middle0055.valid) (.num 3 10 TR31.Binary.Middle0005.groups TR31.Binary.Middle0005.valid)) (.cut ⟨0,0,5,0,0,[]⟩
    (.pro 21) .bc)) (.cut ⟨0,0,10,0,0,[]⟩
    (.pro 24) .bc)) (.num 3 13 TR31.Binary.Middle0029.groups TR31.Binary.Middle0029.valid)) .bc) (.cut ⟨0,0,27,0,0,[]⟩
    (.cut ⟨0,0,22,0,0,[]⟩
    (.cut ⟨0,0,18,0,0,[]⟩
    (.cut ⟨0,0,15,0,0,[]⟩
    (.pro 24) .bc) .bc) .bc) .bc)) (.pro 13))) (.cut ⟨0,0,86,0,0,[3,2]⟩
    (.cut ⟨8,0,6,0,0,[]⟩
    (.cut ⟨9,0,0,0,0,[]⟩
    (.cut ⟨7,3,1,1,0,[]⟩
    (.cut ⟨7,0,0,0,1,[]⟩
    (.cut ⟨2,11,0,4,0,[7]⟩
    (.cut ⟨5,0,0,0,0,[]⟩
    (.cut ⟨1,9,0,2,0,[]⟩
    (.num 4 10 TR31.Binary.Middle0062.groups TR31.Binary.Middle0062.valid) (.num 3 10 TR31.Binary.Middle0007.groups TR31.Binary.Middle0007.valid)) (.pro 3)) (.num 3 12 TR31.Binary.Middle0023.groups TR31.Binary.Middle0023.valid)) (.cut ⟨0,0,8,0,0,[]⟩
    (.pro 27) .bc)) (.cut ⟨0,0,16,0,0,[13]⟩
    (.pro 10) .bc)) (.cut ⟨0,0,20,0,0,[]⟩
    (.cut ⟨0,0,2,0,0,[]⟩
    (.pro 30) .bc) .bc)) (.cut ⟨0,0,25,0,0,[]⟩
    (.pro 36) .bc)) .bc)) (.cut ⟨0,0,49,0,0,[3,2]⟩
    (.cut ⟨3,0,77,0,0,[3]⟩
    (.cut ⟨8,0,7,0,0,[]⟩
    (.cut ⟨9,0,1,0,0,[]⟩
    (.cut ⟨7,3,0,0,0,[]⟩
    (.cut ⟨6,3,0,1,0,[]⟩
    (.cut ⟨6,0,0,0,0,[]⟩
    (.cut ⟨3,6,0,2,0,[]⟩
    (.cut ⟨0,11,0,0,0,[]⟩
    (.num 4 10 TR31.Binary.Middle0059.groups TR31.Binary.Middle0059.valid) (.num 3 10 TR31.Binary.Middle0010.groups TR31.Binary.Middle0010.valid)) (.num 3 11 TR31.Binary.Middle0012.groups TR31.Binary.Middle0012.valid)) (.cut ⟨0,0,3,0,0,[]⟩
    (.pro 24) .bc)) (.num 3 13 TR31.Binary.Middle0030.groups TR31.Binary.Middle0030.valid)) (.num 3 14 TR31.Binary.Middle0036.groups TR31.Binary.Middle0036.valid)) (.cut ⟨0,0,20,0,0,[]⟩
    (.cut ⟨0,0,3,0,0,[]⟩
    (.pro 30) .bc) .bc)) (.cut ⟨0,0,25,0,0,[]⟩
    (.cut ⟨0,0,13,0,0,[]⟩
    (.pro 33) .bc) .bc)) (.cut ⟨0,0,35,0,0,[]⟩
    (.cut ⟨0,0,30,0,0,[]⟩
    (.pro 36) .bc) .bc)) (.cut ⟨0,0,36,0,0,[17]⟩
    (.cut ⟨0,0,30,0,0,[16]⟩
    (.cut ⟨0,0,25,0,0,[15]⟩
    (.pro 12) .bc) .bc) .bc)))
    (.dual (.cut ⟨0,0,167,0,0,[3]⟩
    (.cut ⟨9,0,3,0,0,[3]⟩
    (.cut ⟨11,0,10,0,0,[]⟩
    (.cut ⟨10,0,3,0,0,[]⟩
    (.cut ⟨9,1,0,0,0,[]⟩
    (.cut ⟨8,0,1,0,0,[]⟩
    (.cut ⟨7,0,0,0,0,[]⟩
    (.cut ⟨5,3,0,0,0,[]⟩
    (.cut ⟨0,14,0,2,0,[]⟩
    (.cut ⟨0,11,0,0,0,[]⟩
    (.num 4 10 TR31.Binary.Middle0059.groups TR31.Binary.Middle0059.valid) (.num 3 10 TR31.Binary.Middle0010.groups TR31.Binary.Middle0010.valid)) (.num 3 11 TR31.Binary.Middle0017.groups TR31.Binary.Middle0017.valid)) (.num 3 12 TR31.Binary.Middle0021.groups TR31.Binary.Middle0021.valid)) (.cut ⟨0,0,5,0,0,[]⟩
    (.pro 27) .bc)) (.cut ⟨0,0,13,0,0,[]⟩
    (.pro 30) .bc)) (.cut ⟨0,0,20,0,0,[]⟩
    (.pro 11) .bc)) (.cut ⟨0,0,23,0,0,[]⟩
    (.cut ⟨0,0,9,0,0,[]⟩
    (.pro 33) .bc) .bc)) (.cut ⟨0,0,27,0,0,[]⟩
    (.cut ⟨0,0,22,0,0,[]⟩
    (.pro 36) .bc) .bc)) (.pro 45)) .bc)) := by decide +kernel

theorem r_5_21_251 (rules : Rules) (e : Extra Node.promoteCheck) (pr : Prior 5 21) : Goal 5 21 251 :=
  fastProve rules e (fun _ => pr) test_r_5_21_251

private theorem test_r_5_21_252 : fastRoot Node.promoteCheck 5 21 252 192 60 0
    ⟨5,20,191,60,0,0,[([16411,16413,16414,32783,32791,32795,32797,32798,65551,65559,65563,65565,65566,131087,131095,131099,131101,131102,262159,262167,262171,262173,262174,524303,524311,524315,524317,524318],1)]⟩ ⟨16,20,59,192,0,0,[([131069,131070,163839,180223,188415,192511,194559,195583,196095,196351,196479,196543,196575,196591,196599,196603,196605,196606,294911,311295,319487,323583,325631,326655,327167,327423,327551,327615,327647,327663,327671,327675,327677,327678,557055,573439,581631,585727,587775,588799,589311,589567,589695,589759,589791,589807,589815,589819,589821,589822],1)]⟩
    (.cut ⟨47,14,0,3,0,[0]⟩
    (.cut ⟨41,8,0,0,0,[13]⟩
    (.cut ⟨33,12,0,2,0,[13]⟩
    (.cut ⟨30,0,0,0,0,[13]⟩
    (.cut ⟨0,90,0,3,0,[13]⟩
    (.cut ⟨17,10,0,0,0,[13]⟩
    (.cut ⟨0,56,0,0,0,[]⟩
    (.cut ⟨11,4,0,0,0,[]⟩
    (.cut ⟨8,5,0,2,0,[]⟩
    (.cut ⟨4,11,0,4,0,[]⟩
    (.num 5 10 TR31.Binary.Middle0070.groups TR31.Binary.Middle0070.valid) (.num 4 10 TR31.Binary.Middle0054.groups TR31.Binary.Middle0054.valid)) (.num 4 11 TR31.Binary.Middle0064.groups TR31.Binary.Middle0064.valid)) (.cut ⟨1,4,12,0,0,[]⟩
    (.pro 7) (.num 3 11 TR31.Binary.Middle0015.groups TR31.Binary.Middle0015.valid))) .bc) (.cut ⟨0,4,23,0,0,[]⟩
    (.cut ⟨5,0,0,0,0,[]⟩
    (.cut ⟨2,8,0,0,0,[]⟩
    (.cut ⟨3,3,0,0,0,[]⟩
    (.num 4 10 TR31.Binary.Middle0052.groups TR31.Binary.Middle0052.valid) (.num 3 10 TR31.Binary.Middle0004.groups TR31.Binary.Middle0004.valid)) (.num 3 11 TR31.Binary.Middle0014.groups TR31.Binary.Middle0014.valid)) (.cut ⟨0,0,12,0,0,[]⟩
    (.pro 24) .bc)) .bc)) .bc) (.cut ⟨1,0,40,0,0,[]⟩
    (.pro 11) .bc)) (.cut ⟨7,0,7,0,0,[2]⟩
    (.cut ⟨3,0,57,0,0,[]⟩
    (.cut ⟨0,16,4,0,0,[]⟩
    (.cut ⟨7,0,0,0,0,[]⟩
    (.cut ⟨6,0,0,0,0,[]⟩
    (.cut ⟨5,0,0,0,1,[]⟩
    (.cut ⟨3,3,0,1,0,[5]⟩
    (.num 4 10 TR31.Binary.Middle0056.groups TR31.Binary.Middle0056.valid) (.num 3 10 TR31.Binary.Middle0003.groups TR31.Binary.Middle0003.valid)) (.cut ⟨0,0,5,0,0,[]⟩
    (.pro 21) .bc)) (.cut ⟨0,0,10,0,0,[]⟩
    (.pro 24) .bc)) (.num 3 13 TR31.Binary.Middle0029.groups TR31.Binary.Middle0029.valid)) .bc) (.cut ⟨0,0,26,0,0,[]⟩
    (.cut ⟨0,0,21,0,0,[]⟩
    (.cut ⟨0,0,17,0,0,[]⟩
    (.cut ⟨0,0,14,0,0,[]⟩
    (.pro 24) .bc) .bc) .bc) .bc)) (.pro 13))) (.cut ⟨0,1,103,0,0,[]⟩
    (.cut ⟨8,0,0,0,0,[]⟩
    (.cut ⟨8,3,0,0,0,[]⟩
    (.cut ⟨6,6,0,2,0,[]⟩
    (.cut ⟨0,20,0,10,0,[]⟩
    (.pro 36) (.num 3 13 TR31.Binary.Middle0035.groups TR31.Binary.Middle0035.valid)) (.num 3 14 TR31.Binary.Middle0039.groups TR31.Binary.Middle0039.valid)) (.num 3 15 TR31.Binary.Middle0044.groups TR31.Binary.Middle0044.valid)) (.cut ⟨0,0,25,0,0,[]⟩
    (.pro 36) .bc)) .bc)) (.cut ⟨0,0,128,0,0,[0,2]⟩
    (.cut ⟨9,0,0,0,0,[12]⟩
    (.cut ⟨10,0,6,0,2,[12]⟩
    (.cut ⟨9,0,1,0,0,[12,10]⟩
    (.cut ⟨8,0,1,0,0,[12]⟩
    (.cut ⟨7,0,1,0,0,[12]⟩
    (.cut ⟨4,6,0,3,1,[]⟩
    (.cut ⟨0,12,3,0,0,[6]⟩
    (.cut ⟨0,11,0,0,0,[]⟩
    (.num 4 10 TR31.Binary.Middle0062.groups TR31.Binary.Middle0062.valid) (.num 3 10 TR31.Binary.Middle0010.groups TR31.Binary.Middle0010.valid)) (.num 3 11 TR31.Binary.Middle0020.groups TR31.Binary.Middle0020.valid)) (.pro 18)) (.cut ⟨0,0,5,0,0,[]⟩
    (.pro 27) .bc)) (.cut ⟨0,0,12,0,0,[]⟩
    (.pro 30) .bc)) (.cut ⟨0,0,20,0,0,[]⟩
    (.cut ⟨0,0,2,0,0,[]⟩
    (.pro 30) .bc) .bc)) (.cut ⟨0,0,23,0,0,[]⟩
    (.cut ⟨0,0,11,0,0,[]⟩
    (.pro 33) .bc) .bc)) (.pro 42)) .bc))
    (.dual (.cut ⟨0,0,174,0,3,[17]⟩
    (.cut ⟨9,0,4,0,0,[13]⟩
    (.cut ⟨11,0,9,0,0,[]⟩
    (.cut ⟨10,1,1,0,0,[]⟩
    (.cut ⟨9,1,0,0,0,[]⟩
    (.cut ⟨8,0,1,0,0,[]⟩
    (.cut ⟨7,0,0,0,0,[]⟩
    (.cut ⟨5,3,0,0,0,[]⟩
    (.cut ⟨0,14,0,2,0,[]⟩
    (.cut ⟨0,11,0,0,0,[]⟩
    (.num 4 10 TR31.Binary.Middle0059.groups TR31.Binary.Middle0059.valid) (.num 3 10 TR31.Binary.Middle0010.groups TR31.Binary.Middle0010.valid)) (.num 3 11 TR31.Binary.Middle0017.groups TR31.Binary.Middle0017.valid)) (.num 3 12 TR31.Binary.Middle0021.groups TR31.Binary.Middle0021.valid)) (.cut ⟨0,0,5,0,0,[]⟩
    (.pro 27) .bc)) (.cut ⟨0,0,13,0,0,[]⟩
    (.pro 30) .bc)) (.cut ⟨0,0,20,0,0,[]⟩
    (.pro 11) .bc)) (.cut ⟨0,0,23,0,0,[]⟩
    (.cut ⟨0,1,7,0,0,[]⟩
    (.pro 33) .bc) .bc)) (.cut ⟨0,0,27,0,0,[]⟩
    (.cut ⟨0,0,21,0,0,[]⟩
    (.pro 36) .bc) .bc)) (.pro 45)) (.cut ⟨0,0,48,0,3,[0]⟩
    (.cut ⟨0,0,43,0,0,[0,0]⟩
    .bc .bc) .bc))) := by decide +kernel

theorem r_5_21_252 (rules : Rules) (e : Extra Node.promoteCheck) (pr : Prior 5 21) : Goal 5 21 252 :=
  fastProve rules e (fun _ => pr) test_r_5_21_252

private theorem test_r_5_22_306 : fastRoot Node.promoteCheck 5 22 306 225 69 6
    ⟨5,21,225,69,0,0,[([31,47,55,59,61,62,79,87,91,93,94,103,107,109,110,115,117,118,143,151,155,157,158,167,199,227,229,230,271,279,283,285,286,295,327,355,357,358,527,535,539,541,542,551,583,611,613,614,1039,1047,1051,1053,1054,1063,1095,1123,1125,1126,2063,2071,2075,2077,2078,2087,2119,2147,2149,2150,4111,4119,4123,4125,4126,4135,4167,4195,4197,4198,8207,8215,8219,8221,8222,8231,8263,8291,8293,8294,16399,16407,16411,16413,16414,16423,16455,16483,16485,16486,32783,32791,32795,32797,32798,32807,32839,32867,32869,32870,65551,65559,65563,65565,65566,65575,65607,65635,65637,65638,131087,131095,131099,131101,131102,131111,131143,131171,131173,131174,262159,262167,262171,262173,262174,262183,262215,262243,262245,262246,524303,524311,524315,524317,524318,524327,524359,524387,524389,524390,1048591,1048599,1048603,1048605,1048606,1048615,1048647,1048675,1048677,1048678],6)]⟩ ⟨17,21,69,225,0,0,[([2097049,2097050,2097052,2097065,2097073,2097080,2097097,2097105,2097112,2097121,2097122,2097124,2097128,2097136],6)]⟩
    (.cut ⟨54,0,0,0,0,[3]⟩
    (.cut ⟨42,29,0,3,0,[3]⟩
    (.cut ⟨34,12,0,0,0,[0]⟩
    (.cut ⟨36,1,0,0,0,[]⟩
    (.cut ⟨25,19,0,2,0,[]⟩
    (.cut ⟨20,18,0,8,0,[]⟩
    (.cut ⟨0,72,0,0,0,[]⟩
    (.cut ⟨14,7,0,3,0,[]⟩
    (.cut ⟨0,44,0,0,0,[]⟩
    (.cut ⟨0,33,0,0,0,[]⟩
    (.cut ⟨0,24,0,0,0,[]⟩
    (.num 5 10 TR31.Binary.Middle0070.groups TR31.Binary.Middle0070.valid) .bc) .bc) .bc) (.pro 9)) .bc) (.pro 11)) (.cut ⟨4,0,1,0,0,[2]⟩
    (.cut ⟨5,0,27,0,0,[]⟩
    (.cut ⟨0,15,5,0,0,[]⟩
    (.cut ⟨6,0,0,0,0,[]⟩
    (.cut ⟨5,0,0,0,0,[]⟩
    (.cut ⟨4,0,1,0,0,[]⟩
    (.num 4 10 TR31.Binary.Middle0057.groups TR31.Binary.Middle0057.valid) (.num 3 10 TR31.Binary.Middle0000.groups TR31.Binary.Middle0000.valid)) (.cut ⟨0,0,5,0,0,[]⟩
    (.pro 21) .bc)) (.cut ⟨0,0,10,0,0,[]⟩
    (.pro 24) .bc)) .bc) (.cut ⟨0,0,19,0,0,[]⟩
    (.cut ⟨0,0,15,0,0,[]⟩
    (.cut ⟨0,0,9,0,0,[]⟩
    (.pro 24) .bc) .bc) .bc)) (.pro 12))) (.cut ⟨7,0,0,0,0,[]⟩
    (.cut ⟨0,8,59,1,0,[]⟩
    (.pro 44) (.cut ⟨0,0,27,0,2,[14]⟩
    (.cut ⟨0,0,20,0,0,[13,13]⟩
    (.cut ⟨0,0,18,0,0,[12,12]⟩
    (.pro 9) .bc) .bc) .bc)) (.pro 39))) (.cut ⟨4,0,0,0,0,[0]⟩
    (.cut ⟨0,22,23,0,33,[]⟩
    (.cut ⟨5,0,4,0,0,[10]⟩
    (.cut ⟨4,0,34,0,0,[]⟩
    (.cut ⟨6,0,0,0,0,[]⟩
    (.cut ⟨6,0,0,0,0,[]⟩
    (.cut ⟨5,0,0,0,0,[]⟩
    (.cut ⟨3,3,1,1,0,[]⟩
    (.num 4 10 TR31.Binary.Middle0057.groups TR31.Binary.Middle0057.valid) (.num 3 10 TR31.Binary.Middle0002.groups TR31.Binary.Middle0002.valid)) (.cut ⟨0,0,4,0,0,[]⟩
    (.pro 21) .bc)) (.cut ⟨0,0,9,0,0,[]⟩
    (.pro 24) .bc)) (.cut ⟨0,0,14,0,0,[]⟩
    (.pro 3) .bc)) (.cut ⟨0,0,20,0,0,[]⟩
    (.cut ⟨0,0,16,0,0,[]⟩
    (.cut ⟨0,0,13,0,0,[]⟩
    (.cut ⟨0,0,6,0,0,[]⟩
    (.pro 21) .bc) .bc) .bc) .bc)) (.cut ⟨0,0,24,0,0,[]⟩
    (.cut ⟨0,0,19,0,0,[]⟩
    (.cut ⟨0,0,15,0,0,[]⟩
    (.cut ⟨0,0,4,0,0,[]⟩
    (.pro 24) .bc) .bc) .bc) .bc)) .bc) (.pro 42))) (.cut ⟨0,0,115,0,0,[3,2]⟩
    (.cut ⟨9,0,4,0,0,[]⟩
    (.cut ⟨10,0,5,0,0,[]⟩
    (.cut ⟨9,0,3,0,0,[]⟩
    (.cut ⟨8,0,1,0,0,[]⟩
    (.cut ⟨6,3,0,0,0,[]⟩
    (.cut ⟨0,17,0,4,0,[]⟩
    (.cut ⟨0,13,1,0,0,[]⟩
    (.cut ⟨0,11,0,0,0,[]⟩
    (.num 4 10 TR31.Binary.Middle0059.groups TR31.Binary.Middle0059.valid) (.num 3 10 TR31.Binary.Middle0010.groups TR31.Binary.Middle0010.valid)) (.num 3 11 TR31.Binary.Middle0019.groups TR31.Binary.Middle0019.valid)) (.num 3 12 TR31.Binary.Middle0027.groups TR31.Binary.Middle0027.valid)) (.pro 10)) (.cut ⟨0,0,7,0,0,[]⟩
    (.pro 30) .bc)) (.cut ⟨0,0,17,0,0,[]⟩
    (.pro 33) .bc)) (.cut ⟨0,0,23,0,0,[]⟩
    (.cut ⟨0,0,5,0,0,[]⟩
    (.pro 33) .bc) .bc)) (.pro 42)) .bc)) (.cut ⟨7,0,0,0,72,[3]⟩
    (.cut ⟨6,0,14,0,1,[3,13]⟩
    (.cut ⟨4,0,81,0,0,[12]⟩
    (.cut ⟨0,23,3,0,0,[]⟩
    (.pro 48) .bc) (.cut ⟨0,0,34,0,0,[]⟩
    (.cut ⟨0,0,29,0,0,[]⟩
    (.cut ⟨0,0,25,0,0,[]⟩
    (.pro 33) .bc) .bc) .bc)) (.cut ⟨0,0,38,0,0,[]⟩
    (.cut ⟨0,0,32,0,0,[]⟩
    (.cut ⟨0,0,27,0,0,[]⟩
    (.cut ⟨0,0,23,0,0,[]⟩
    (.pro 33) .bc) .bc) .bc) .bc)) (.pro 48)))
    (.dual (.cut ⟨0,0,203,0,1,[3]⟩
    (.cut ⟨10,0,5,0,0,[3,14]⟩
    (.cut ⟨12,0,15,0,0,[]⟩
    (.cut ⟨11,0,7,0,0,[]⟩
    (.cut ⟨10,1,0,0,0,[]⟩
    (.cut ⟨9,1,0,0,0,[]⟩
    (.cut ⟨6,6,0,0,0,[]⟩
    (.cut ⟨5,6,0,3,0,[]⟩
    (.cut ⟨6,0,0,0,0,[]⟩
    (.cut ⟨0,14,0,2,0,[]⟩
    (.cut ⟨0,11,0,0,0,[]⟩
    (.num 4 10 TR31.Binary.Middle0059.groups TR31.Binary.Middle0059.valid) (.num 3 10 TR31.Binary.Middle0010.groups TR31.Binary.Middle0010.valid)) (.num 3 11 TR31.Binary.Middle0017.groups TR31.Binary.Middle0017.valid)) (.pro 27)) (.num 3 13 TR31.Binary.Middle0032.groups TR31.Binary.Middle0032.valid)) (.num 3 14 TR31.Binary.Middle0041.groups TR31.Binary.Middle0041.valid)) (.cut ⟨0,0,17,0,0,[]⟩
    (.pro 11) .bc)) (.cut ⟨0,0,23,0,0,[]⟩
    (.cut ⟨0,1,3,0,0,[]⟩
    (.pro 33) .bc) .bc)) (.cut ⟨0,0,27,0,0,[]⟩
    (.cut ⟨0,0,16,0,0,[]⟩
    (.pro 36) .bc) .bc)) (.cut ⟨0,0,32,0,0,[]⟩
    (.cut ⟨0,0,26,0,0,[]⟩
    (.cut ⟨0,0,4,0,0,[]⟩
    (.pro 36) .bc) .bc) .bc)) (.pro 48)) .bc)) := by decide +kernel

theorem r_5_22_306 (rules : Rules) (e : Extra Node.promoteCheck) (pr : Prior 5 22) : Goal 5 22 306 :=
  fastProve rules e (fun _ => pr) test_r_5_22_306

private theorem test_r_5_22_307 : fastRoot Node.promoteCheck 5 22 307 237 70 0
    ⟨5,21,236,70,0,0,[([4123,4125,4126,8207,8215,8219,8221,8222,16399,16407,16411,16413,16414,32783,32791,32795,32797,32798,65551,65559,65563,65565,65566,131087,131095,131099,131101,131102,262159,262167,262171,262173,262174,524303,524311,524315,524317,524318,1048591,1048599,1048603,1048605,1048606],1)]⟩ ⟨17,21,69,237,0,0,[([393199,393207,393211,393213,393214,589823,622591,638975,647167,651263,653311,654335,654847,655103,655231,655295,655327,655343,655351,655355,655357,655358,1114111,1146879,1163263,1171455,1175551,1177599,1178623,1179135,1179391,1179519,1179583,1179615,1179631,1179639,1179643,1179645,1179646],1)]⟩
    (.cut ⟨57,9,0,3,0,[0]⟩
    (.cut ⟨48,12,0,6,0,[11]⟩
    (.cut ⟨43,1,0,0,0,[11]⟩
    (.cut ⟨0,134,0,0,0,[11]⟩
    (.cut ⟨28,7,0,0,0,[11]⟩
    (.cut ⟨24,2,0,1,0,[11]⟩
    (.cut ⟨0,71,0,0,0,[11]⟩
    (.cut ⟨15,2,0,0,0,[11]⟩
    (.cut ⟨9,12,0,6,0,[11]⟩
    (.cut ⟨9,1,0,0,0,[]⟩
    (.cut ⟨0,23,0,0,0,[]⟩
    (.num 5 10 TR31.Binary.Middle0067.groups TR31.Binary.Middle0067.valid) .bc) (.num 4 11 TR31.Binary.Middle0063.groups TR31.Binary.Middle0063.valid)) (.cut ⟨0,0,10,0,0,[2]⟩
    (.cut ⟨4,0,0,0,0,[]⟩
    (.num 4 10 TR31.Binary.Middle0053.groups TR31.Binary.Middle0053.valid) (.num 3 10 TR31.Binary.Middle0001.groups TR31.Binary.Middle0001.valid)) .bc)) (.cut ⟨1,2,21,0,0,[]⟩
    (.pro 8) (.cut ⟨0,0,16,0,0,[]⟩
    (.cut ⟨0,0,12,0,0,[]⟩
    (.cut ⟨0,0,7,0,0,[]⟩
    (.cut ⟨0,1,0,0,0,[]⟩
    (.cut ⟨0,1,0,0,0,[]⟩
    .bc .bc) .bc) .bc) .bc) .bc))) .bc) (.cut ⟨1,0,36,0,0,[2]⟩
    (.cut ⟨6,0,0,0,0,[]⟩
    (.cut ⟨6,0,0,0,0,[]⟩
    (.cut ⟨0,14,0,5,0,[]⟩
    (.pro 28) (.num 3 11 TR31.Binary.Middle0016.groups TR31.Binary.Middle0016.valid)) (.cut ⟨0,0,11,0,0,[]⟩
    (.pro 24) .bc)) (.cut ⟨0,0,14,0,0,[]⟩
    (.cut ⟨0,0,3,0,0,[]⟩
    (.pro 24) .bc) .bc)) (.cut ⟨0,0,23,0,0,[]⟩
    (.pro 10) .bc))) (.cut ⟨0,5,60,0,0,[]⟩
    (.pro 11) .bc)) .bc) (.cut ⟨0,1,88,0,0,[]⟩
    (.pro 52) .bc)) (.cut ⟨0,0,117,0,0,[2]⟩
    (.cut ⟨8,0,2,0,0,[]⟩
    (.cut ⟨10,0,6,0,0,[]⟩
    (.cut ⟨0,24,6,1,0,[]⟩
    (.pro 44) (.num 3 15 TR31.Binary.Middle0048.groups TR31.Binary.Middle0048.valid)) (.cut ⟨0,0,23,0,0,[]⟩
    (.cut ⟨0,0,13,0,0,[]⟩
    (.pro 33) .bc) .bc)) (.pro 42)) .bc)) (.cut ⟨0,0,148,0,9,[0,2]⟩
    (.cut ⟨9,0,5,0,0,[10,13]⟩
    (.cut ⟨11,0,10,0,0,[10]⟩
    (.cut ⟨10,0,3,0,0,[10]⟩
    (.cut ⟨9,0,3,0,0,[10]⟩
    (.cut ⟨8,0,1,0,0,[10]⟩
    (.cut ⟨7,0,0,0,0,[10]⟩
    (.cut ⟨1,14,0,3,0,[10]⟩
    (.cut ⟨2,8,0,0,0,[10]⟩
    (.cut ⟨0,11,0,0,0,[]⟩
    (.num 4 10 TR31.Binary.Middle0059.groups TR31.Binary.Middle0059.valid) (.num 3 10 TR31.Binary.Middle0010.groups TR31.Binary.Middle0010.valid)) (.num 3 11 TR31.Binary.Middle0013.groups TR31.Binary.Middle0013.valid)) (.num 3 12 TR31.Binary.Middle0024.groups TR31.Binary.Middle0024.valid)) (.cut ⟨0,0,3,0,0,[]⟩
    (.pro 27) .bc)) (.cut ⟨0,0,11,0,0,[]⟩
    (.pro 30) .bc)) (.cut ⟨0,0,20,0,0,[]⟩
    (.pro 3) .bc)) (.cut ⟨0,0,23,0,0,[]⟩
    (.cut ⟨0,0,7,0,0,[]⟩
    (.pro 33) .bc) .bc)) (.cut ⟨0,0,27,0,0,[]⟩
    (.cut ⟨0,0,20,0,0,[]⟩
    (.pro 36) .bc) .bc)) (.pro 45)) .bc))
    (.dual (.cut ⟨0,0,208,0,10,[19]⟩
    (.cut ⟨10,0,0,0,0,[14]⟩
    (.cut ⟨12,0,15,0,0,[]⟩
    (.cut ⟨12,0,0,0,0,[]⟩
    (.cut ⟨10,0,3,0,0,[]⟩
    (.cut ⟨9,1,0,0,0,[]⟩
    (.cut ⟨8,0,1,0,0,[]⟩
    (.cut ⟨5,6,0,2,0,[]⟩
    (.cut ⟨3,8,0,0,0,[]⟩
    (.cut ⟨0,14,0,2,0,[]⟩
    (.cut ⟨0,11,0,0,0,[]⟩
    (.num 4 10 TR31.Binary.Middle0059.groups TR31.Binary.Middle0059.valid) (.num 3 10 TR31.Binary.Middle0010.groups TR31.Binary.Middle0010.valid)) (.num 3 11 TR31.Binary.Middle0017.groups TR31.Binary.Middle0017.valid)) (.num 3 12 TR31.Binary.Middle0022.groups TR31.Binary.Middle0022.valid)) (.num 3 13 TR31.Binary.Middle0033.groups TR31.Binary.Middle0033.valid)) (.cut ⟨0,0,9,0,0,[]⟩
    (.pro 30) .bc)) (.cut ⟨0,0,16,0,0,[]⟩
    (.pro 11) .bc)) (.cut ⟨0,0,23,0,0,[]⟩
    (.cut ⟨0,0,5,0,0,[]⟩
    (.pro 33) .bc) .bc)) (.cut ⟨0,0,26,0,0,[]⟩
    (.cut ⟨0,0,9,0,0,[]⟩
    (.pro 36) .bc) .bc)) (.cut ⟨0,0,32,0,0,[]⟩
    (.cut ⟨0,0,26,0,0,[]⟩
    (.cut ⟨0,0,4,0,0,[]⟩
    (.pro 36) .bc) .bc) .bc)) (.pro 48)) (.cut ⟨0,0,52,0,0,[19]⟩
    .bc .bc))) := by decide +kernel

theorem r_5_22_307 (rules : Rules) (e : Extra Node.promoteCheck) (pr : Prior 5 22) : Goal 5 22 307 :=
  fastProve rules e (fun _ => pr) test_r_5_22_307

private theorem test_r_5_23_369 : fastRoot Node.promoteCheck 5 23 369 289 80 0
    ⟨5,22,289,80,0,0,[]⟩ ⟨18,22,80,289,0,0,[]⟩
    (.cut ⟨69,2,0,0,0,[]⟩
    (.cut ⟨59,2,0,0,0,[]⟩
    (.cut ⟨46,20,0,9,0,[]⟩
    (.cut ⟨43,1,0,0,0,[]⟩
    (.cut ⟨29,28,0,13,0,[]⟩
    (.cut ⟨23,27,0,13,0,[]⟩
    (.cut ⟨20,18,0,9,0,[]⟩
    (.cut ⟨0,74,0,13,0,[]⟩
    (.cut ⟨0,57,0,0,0,[]⟩
    (.cut ⟨0,44,0,0,0,[]⟩
    (.cut ⟨0,33,0,0,0,[]⟩
    (.cut ⟨0,24,0,0,0,[]⟩
    (.num 5 10 TR31.Binary.Middle0068.groups TR31.Binary.Middle0068.valid) .bc) .bc) .bc) .bc) .bc) (.pro 22)) (.pro 12)) (.pro 13)) (.pro 14)) (.cut ⟨7,0,2,0,0,[2]⟩
    (.cut ⟨2,0,106,0,2,[]⟩
    (.cut ⟨7,2,0,0,0,[11]⟩
    (.cut ⟨0,25,5,10,0,[]⟩
    (.pro 44) (.num 3 15 TR31.Binary.Middle0047.groups TR31.Binary.Middle0047.valid)) (.pro 13)) (.cut ⟨0,0,36,0,0,[]⟩
    (.cut ⟨0,0,31,0,0,[]⟩
    (.cut ⟨0,0,27,0,0,[]⟩
    (.pro 33) .bc) .bc) .bc)) (.pro 15))) (.cut ⟨0,0,161,0,0,[]⟩
    (.pro 15) .bc)) (.cut ⟨0,0,208,0,0,[]⟩
    (.pro 16) .bc))
    (.dual (.cut ⟨0,0,245,0,0,[]⟩
    (.cut ⟨12,0,0,0,0,[]⟩
    (.cut ⟨12,0,36,0,0,[]⟩
    (.cut ⟨12,0,7,0,0,[]⟩
    (.cut ⟨12,0,0,0,0,[]⟩
    (.cut ⟨10,1,1,0,0,[]⟩
    (.cut ⟨9,1,0,0,0,[]⟩
    (.cut ⟨2,17,0,0,0,[]⟩
    (.cut ⟨5,6,0,3,0,[]⟩
    (.cut ⟨6,0,0,0,0,[]⟩
    (.cut ⟨0,14,0,2,0,[]⟩
    (.cut ⟨0,11,0,0,0,[]⟩
    (.num 4 10 TR31.Binary.Middle0059.groups TR31.Binary.Middle0059.valid) (.num 3 10 TR31.Binary.Middle0010.groups TR31.Binary.Middle0010.valid)) (.num 3 11 TR31.Binary.Middle0017.groups TR31.Binary.Middle0017.valid)) (.pro 27)) (.num 3 13 TR31.Binary.Middle0032.groups TR31.Binary.Middle0032.valid)) (.num 3 14 TR31.Binary.Middle0043.groups TR31.Binary.Middle0043.valid)) (.cut ⟨0,0,13,0,0,[]⟩
    (.pro 11) .bc)) (.cut ⟨0,0,23,0,0,[]⟩
    (.pro 12) .bc)) (.cut ⟨0,0,26,0,0,[]⟩
    (.cut ⟨0,0,6,0,0,[]⟩
    (.pro 36) .bc) .bc)) (.cut ⟨0,0,32,0,0,[]⟩
    (.cut ⟨0,0,19,0,0,[]⟩
    (.pro 39) .bc) .bc)) (.cut ⟨0,0,37,0,0,[]⟩
    (.cut ⟨0,0,32,0,0,[]⟩
    (.cut ⟨0,0,23,0,0,[]⟩
    (.pro 39) .bc) .bc) .bc)) (.pro 51)) .bc)) := by decide +kernel

theorem r_5_23_369 (rules : Rules) (e : Extra Node.promoteCheck) (pr : Prior 5 23) : Goal 5 23 369 :=
  fastProve rules e (fun _ => pr) test_r_5_23_369

end TR31.Forest.MiddleFive
