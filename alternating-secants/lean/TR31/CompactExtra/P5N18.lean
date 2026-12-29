module
public import TR31.CompactExtra.Block000
public import TR31.CompactExtra.Block027
public import TR31.CompactExtra.Block045
public import TR31.CompactExtra.Block062
public import TR31.CompactExtra.Block076
public import TR31.Forest
public import TR31.ForestFast
public import TR31.NodePromoteCheck

/- Emitted by code/orbit/forest.py. -/
@[expose] public section
namespace TR31.Forest.CompactExtra
set_option maxRecDepth 85000
set_option maxHeartbeats 150000000
set_option Elab.async false

private theorem test_r_5_18_129 : fastRoot Node.promoteCheck 5 18 129 93 36 0
    ⟨5,17,93,36,0,0,[]⟩ ⟨13,17,36,93,0,0,[]⟩
    (.cut ⟨29,0,0,0,0,[]⟩
    (.cut ⟨20,16,0,0,0,[]⟩
    (.cut ⟨15,18,0,8,0,[]⟩
    (.cut ⟨14,6,0,0,0,[]⟩
    (.cut ⟨0,43,0,0,0,[]⟩
    (.cut ⟨9,1,0,0,0,[]⟩
    (.cut ⟨6,3,0,0,0,[]⟩
    (.num 5 10 TR31.Binary.CompactExtra0070.groups TR31.Binary.CompactExtra0070.valid) (.num 4 10 TR31.Binary.CompactExtra0022.groups TR31.Binary.CompactExtra0022.valid)) (.num 4 11 TR31.Binary.CompactExtra0076.groups TR31.Binary.CompactExtra0076.valid)) .bc) (.cut ⟨0,6,15,0,0,[]⟩
    (.pro 32) .bc)) (.cut ⟨0,0,26,0,0,[2]⟩
    (.cut ⟨1,10,3,0,0,[]⟩
    (.pro 8) (.num 3 12 TR31.Binary.CompactExtra0026.groups TR31.Binary.CompactExtra0026.valid)) .bc)) (.cut ⟨0,4,43,0,0,[]⟩
    (.cut ⟨6,0,0,0,0,[]⟩
    (.cut ⟨6,0,0,0,0,[]⟩
    (.cut ⟨5,0,0,0,0,[]⟩
    (.cut ⟨3,3,0,1,0,[]⟩
    (.num 4 10 TR31.Binary.CompactExtra0043.groups TR31.Binary.CompactExtra0043.valid) (.pro 7)) (.cut ⟨0,0,3,0,0,[]⟩
    (.pro 21) .bc)) (.cut ⟨0,0,8,0,0,[]⟩
    (.pro 24) .bc)) (.cut ⟨0,0,14,0,0,[]⟩
    (.pro 27) .bc)) .bc)) (.cut ⟨7,0,0,0,29,[]⟩
    (.cut ⟨5,0,0,0,3,[9]⟩
    (.cut ⟨4,0,21,0,2,[8]⟩
    (.cut ⟨4,0,7,0,0,[7]⟩
    (.cut ⟨5,0,0,0,0,[]⟩
    (.cut ⟨4,1,0,0,0,[]⟩
    (.num 4 10 TR31.Binary.CompactExtra0037.groups TR31.Binary.CompactExtra0037.valid) (.pro 7)) (.cut ⟨0,0,4,0,0,[]⟩
    (.pro 21) .bc)) (.cut ⟨0,0,13,0,0,[]⟩
    (.cut ⟨0,0,5,0,0,[]⟩
    (.pro 21) .bc) .bc)) (.cut ⟨0,0,16,0,0,[]⟩
    (.cut ⟨0,0,13,0,0,[]⟩
    (.cut ⟨0,0,8,0,0,[]⟩
    (.pro 21) .bc) .bc) .bc)) (.cut ⟨0,0,19,0,0,[]⟩
    (.cut ⟨0,0,15,0,0,[]⟩
    (.cut ⟨0,0,12,0,0,[]⟩
    (.pro 24) .bc) .bc) .bc)) (.pro 36)))
    (.dual (.cut ⟨2,0,85,0,0,[]⟩
    (.cut ⟨6,0,8,0,0,[]⟩
    (.cut ⟨8,0,0,0,0,[]⟩
    (.cut ⟨7,0,0,0,0,[]⟩
    (.cut ⟨6,0,0,0,0,[]⟩
    (.cut ⟨5,0,0,0,0,[]⟩
    (.cut ⟨2,6,0,0,0,[]⟩
    (.num 4 10 TR31.Binary.CompactExtra0053.groups TR31.Binary.CompactExtra0053.valid) (.num 3 10 TR31.Binary.CompactExtra0000.groups TR31.Binary.CompactExtra0000.valid)) (.cut ⟨0,0,2,0,0,[]⟩
    (.pro 21) .bc)) (.cut ⟨0,0,7,0,0,[]⟩
    (.pro 24) .bc)) (.cut ⟨0,0,13,0,0,[]⟩
    (.pro 27) .bc)) (.num 3 14 TR31.Binary.CompactExtra0078.groups TR31.Binary.CompactExtra0078.valid)) (.cut ⟨0,0,23,0,0,[]⟩
    (.pro 33) .bc)) (.cut ⟨0,0,31,0,2,[]⟩
    (.cut ⟨0,0,22,0,0,[14]⟩
    (.cut ⟨0,0,22,0,0,[13]⟩
    (.cut ⟨0,0,18,0,0,[]⟩
    (.cut ⟨0,0,15,0,0,[]⟩
    (.pro 24) .bc) .bc) .bc) .bc) .bc))) := by decide +kernel

theorem r_5_18_129 (rules : Rules) (e : Extra Node.promoteCheck) (pr : Prior 5 18) : Goal 5 18 129 :=
  fastProve rules e (fun _ => pr) test_r_5_18_129

private theorem test_r_5_18_130 : fastRoot Node.promoteCheck 5 18 130 92 36 1
    ⟨5,17,92,36,0,0,[([94,103,107,109,110,115,117,118,143,151,155,157,158,167,199,227,229,230,271,279,283,285,286,295,327,355,357,358,527,535,539,541,542,551,583,611,613,614,1039,1047,1051,1053,1054,1063,1095,1123,1125,1126,2063,2071,2075,2077,2078,2087,2119,2147,2149,2150,4111,4119,4123,4125,4126,4135,4167,4195,4197,4198,8207,8215,8219,8221,8222,8231,8263,8291,8293,8294,16399,16407,16411,16413,16414,16423,16455,16483,16485,16486,32783,32791,32795,32797,32798,32807,32839,32867,32869,32870,65551,65559,65563,65565,65566,65575,65607,65635,65637,65638],1)]⟩ ⟨13,17,36,92,0,0,[([130972,130985,130993,131000,131017,131025,131032,131041,131042,131044,131048,131056],1)]⟩
    (.cut ⟨29,0,0,0,0,[6]⟩
    (.cut ⟨22,6,0,1,0,[3]⟩
    (.cut ⟨14,20,0,0,0,[3]⟩
    (.cut ⟨11,17,0,1,0,[]⟩
    (.cut ⟨12,1,0,0,0,[]⟩
    (.cut ⟨4,20,0,7,0,[]⟩
    (.cut ⟨0,24,0,0,0,[]⟩
    (.num 5 10 TR31.Binary.CompactExtra0063.groups TR31.Binary.CompactExtra0063.valid) .bc) (.num 4 11 TR31.Binary.CompactExtra0072.groups TR31.Binary.CompactExtra0072.valid)) (.cut ⟨2,0,1,0,0,[]⟩
    (.cut ⟨4,0,1,0,0,[]⟩
    (.num 4 10 TR31.Binary.CompactExtra0044.groups TR31.Binary.CompactExtra0044.valid) (.num 3 10 TR31.Binary.CompactExtra0012.groups TR31.Binary.CompactExtra0012.valid)) (.cut ⟨0,0,11,0,0,[]⟩
    (.pro 21) .bc))) (.cut ⟨0,4,14,0,0,[2]⟩
    (.cut ⟨0,12,2,0,0,[]⟩
    (.pro 28) (.num 3 11 TR31.Binary.CompactExtra0020.groups TR31.Binary.CompactExtra0020.valid)) .bc)) (.cut ⟨0,4,27,0,0,[4]⟩
    (.cut ⟨0,16,0,0,0,[4]⟩
    (.pro 7) (.num 3 12 TR31.Binary.CompactExtra0055.groups TR31.Binary.CompactExtra0055.valid)) .bc)) (.cut ⟨0,4,41,0,0,[0,2]⟩
    (.pro 9) (.cut ⟨0,0,23,0,0,[13]⟩
    (.cut ⟨0,0,19,0,0,[12]⟩
    (.cut ⟨0,0,15,0,0,[11]⟩
    (.pro 8) .bc) .bc) .bc))) (.cut ⟨1,0,63,0,0,[5]⟩
    (.pro 10) (.cut ⟨0,0,27,0,0,[14]⟩
    (.cut ⟨0,0,22,0,0,[13]⟩
    (.cut ⟨0,0,18,0,0,[12]⟩
    (.cut ⟨0,0,15,0,0,[11]⟩
    (.pro 24) .bc) .bc) .bc) .bc)))
    (.dual (.cut ⟨2,0,84,0,2,[3]⟩
    (.cut ⟨7,0,0,0,0,[3,10]⟩
    (.cut ⟨8,0,0,0,0,[2]⟩
    (.cut ⟨0,17,6,1,0,[]⟩
    (.pro 36) (.num 3 13 TR31.Binary.CompactExtra0075.groups TR31.Binary.CompactExtra0075.valid)) (.num 3 14 TR31.Binary.CompactExtra0077.groups TR31.Binary.CompactExtra0077.valid)) (.cut ⟨0,0,22,0,0,[14]⟩
    (.cut ⟨0,0,7,0,0,[13]⟩
    (.pro 30) .bc) .bc)) (.cut ⟨0,0,31,0,4,[15]⟩
    (.cut ⟨0,0,19,0,0,[14,14]⟩
    (.cut ⟨0,0,20,0,0,[13,13]⟩
    (.cut ⟨0,0,18,0,0,[12]⟩
    (.cut ⟨0,0,15,0,0,[11]⟩
    (.pro 5) .bc) .bc) .bc) .bc) .bc))) := by decide +kernel

theorem r_5_18_130 (rules : Rules) (e : Extra Node.promoteCheck) (pr : Prior 5 18) : Goal 5 18 130 :=
  fastProve rules e (fun _ => pr) test_r_5_18_130

end TR31.Forest.CompactExtra
