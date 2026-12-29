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

private theorem test_r_5_17_101 : fastRoot Node.promoteCheck 5 17 101 66 29 3
    ⟨5,16,66,29,0,0,[([31,47,55,59,61,62,79,87,91,93,94,103,107,109,110,115,117,118,143,151,155,157,158,167,199,227,229,230,271,279,283,285,286,295,327,355,357,358,527,535,539,541,542,551,583,611,613,614,1039,1047,1051,1053,1054,1063,1095,1123,1125,1126,2063,2071,2075,2077,2078,2087,2119,2147,2149,2150,4111,4119,4123,4125,4126,4135,4167,4195,4197,4198,8207,8215,8219,8221,8222,8231,8263,8291,8293,8294,16399,16407,16411,16413,16414,16423,16455,16483,16485,16486,32783,32791,32795,32797,32798,32807,32839,32867,32869,32870],3)]⟩ ⟨12,16,29,66,0,0,[([65433,65434,65436,65449,65457,65464,65481,65489,65496,65505,65506,65508,65512,65520],3)]⟩
    (.cut ⟨21,2,0,0,0,[3]⟩
    (.cut ⟨18,4,0,2,0,[3]⟩
    (.cut ⟨11,6,0,0,0,[0]⟩
    (.cut ⟨12,1,0,0,0,[]⟩
    (.cut ⟨4,20,0,7,0,[]⟩
    (.cut ⟨0,24,0,0,0,[]⟩
    (.num 5 10 TR31.Binary.CompactExtra0063.groups TR31.Binary.CompactExtra0063.valid) .bc) (.num 4 11 TR31.Binary.CompactExtra0072.groups TR31.Binary.CompactExtra0072.valid)) (.cut ⟨2,0,1,0,0,[]⟩
    (.cut ⟨4,0,1,0,0,[]⟩
    (.num 4 10 TR31.Binary.CompactExtra0044.groups TR31.Binary.CompactExtra0044.valid) (.num 3 10 TR31.Binary.CompactExtra0012.groups TR31.Binary.CompactExtra0012.valid)) (.cut ⟨0,0,11,0,0,[]⟩
    (.pro 21) .bc))) (.cut ⟨0,0,8,0,0,[0]⟩
    (.cut ⟨0,9,8,0,0,[]⟩
    (.pro 28) (.num 3 11 TR31.Binary.CompactExtra0018.groups TR31.Binary.CompactExtra0018.valid)) (.cut ⟨0,0,14,0,0,[11]⟩
    (.cut ⟨0,0,5,0,0,[10]⟩
    (.pro 21) .bc) .bc))) (.cut ⟨2,0,21,0,0,[3,2]⟩
    (.cut ⟨5,0,2,0,0,[]⟩
    (.cut ⟨0,12,4,3,0,[]⟩
    (.pro 28) (.num 3 11 TR31.Binary.CompactExtra0021.groups TR31.Binary.CompactExtra0021.valid)) (.cut ⟨0,0,12,0,0,[]⟩
    (.pro 3) .bc)) (.cut ⟨0,0,18,0,0,[]⟩
    (.cut ⟨0,0,15,0,0,[]⟩
    (.cut ⟨0,0,7,0,0,[]⟩
    (.pro 7) .bc) .bc) .bc))) (.cut ⟨0,0,40,0,0,[3]⟩
    (.cut ⟨5,0,1,0,0,[3]⟩
    (.cut ⟨6,0,0,0,0,[]⟩
    (.cut ⟨5,0,1,0,0,[]⟩
    (.cut ⟨4,0,1,0,1,[]⟩
    (.num 4 10 TR31.Binary.CompactExtra0048.groups TR31.Binary.CompactExtra0048.valid) (.num 3 10 TR31.Binary.CompactExtra0002.groups TR31.Binary.CompactExtra0002.valid)) (.cut ⟨0,0,6,0,0,[]⟩
    (.pro 21) .bc)) (.cut ⟨0,0,10,0,0,[]⟩
    (.pro 24) .bc)) (.cut ⟨0,0,15,0,0,[]⟩
    (.cut ⟨0,0,5,0,0,[]⟩
    (.pro 24) .bc) .bc)) (.cut ⟨0,0,21,0,0,[13]⟩
    (.cut ⟨0,0,17,0,0,[12]⟩
    (.cut ⟨0,0,14,0,0,[11]⟩
    (.cut ⟨0,0,9,0,0,[10]⟩
    (.pro 21) .bc) .bc) .bc) .bc)))
    (.dual (.cut ⟨1,0,66,0,0,[3]⟩
    (.cut ⟨6,0,0,0,0,[3]⟩
    (.cut ⟨7,0,0,0,0,[]⟩
    (.cut ⟨6,0,0,0,0,[]⟩
    (.cut ⟨5,0,1,0,0,[]⟩
    (.cut ⟨4,1,0,0,0,[]⟩
    (.num 4 10 TR31.Binary.CompactExtra0037.groups TR31.Binary.CompactExtra0037.valid) (.pro 7)) (.cut ⟨0,0,5,0,0,[]⟩
    (.pro 21) .bc)) (.cut ⟨0,0,9,0,0,[]⟩
    (.pro 24) .bc)) (.num 3 13 TR31.Binary.CompactExtra0073.groups TR31.Binary.CompactExtra0073.valid)) (.cut ⟨0,0,18,0,0,[13]⟩
    (.cut ⟨0,0,4,0,0,[0]⟩
    (.pro 27) .bc) .bc)) (.cut ⟨0,0,28,0,0,[14]⟩
    (.cut ⟨0,0,23,0,0,[13]⟩
    (.cut ⟨0,0,19,0,0,[12]⟩
    (.cut ⟨0,0,16,0,0,[11]⟩
    .bc .bc) .bc) .bc) .bc))) := by decide +kernel

theorem r_5_17_101 (rules : Rules) (e : Extra Node.promoteCheck) (pr : Prior 5 17) : Goal 5 17 101 :=
  fastProve rules e (fun _ => pr) test_r_5_17_101

private theorem test_r_5_17_102 : fastRoot Node.promoteCheck 5 17 102 72 30 0
    ⟨5,16,71,30,0,0,[([541,542,1039,1047,1051,1053,1054,2063,2071,2075,2077,2078,4111,4119,4123,4125,4126,8207,8215,8219,8221,8222,16399,16407,16411,16413,16414,32783,32791,32795,32797,32798],1)]⟩ ⟨12,16,29,72,0,0,[([8187,8189,8190,10239,11263,11775,12031,12159,12223,12255,12271,12279,12283,12285,12286,18431,19455,19967,20223,20351,20415,20447,20463,20471,20475,20477,20478,34815,35839,36351,36607,36735,36799,36831,36847,36855,36859,36861,36862],1)]⟩
    (.cut ⟨22,7,0,2,0,[0]⟩
    (.cut ⟨17,10,0,2,0,[8]⟩
    (.cut ⟨14,6,0,0,0,[8]⟩
    (.cut ⟨12,1,0,0,0,[8]⟩
    (.cut ⟨0,32,0,0,0,[8]⟩
    (.cut ⟨5,7,0,2,0,[8]⟩
    (.num 5 10 TR31.Binary.CompactExtra0067.groups TR31.Binary.CompactExtra0067.valid) (.num 4 10 TR31.Binary.CompactExtra0023.groups TR31.Binary.CompactExtra0023.valid)) .bc) (.cut ⟨2,0,4,0,0,[]⟩
    (.cut ⟨4,0,0,0,0,[]⟩
    (.num 4 10 TR31.Binary.CompactExtra0044.groups TR31.Binary.CompactExtra0044.valid) (.num 3 10 TR31.Binary.CompactExtra0011.groups TR31.Binary.CompactExtra0011.valid)) (.cut ⟨0,0,11,0,0,[]⟩
    (.pro 21) .bc))) (.cut ⟨0,6,18,0,0,[]⟩
    (.pro 32) .bc)) (.cut ⟨0,3,31,0,0,[2]⟩
    (.cut ⟨5,0,0,0,0,[]⟩
    (.cut ⟨5,0,0,0,0,[]⟩
    (.cut ⟨4,0,1,0,0,[]⟩
    (.num 4 10 TR31.Binary.CompactExtra0042.groups TR31.Binary.CompactExtra0042.valid) (.num 3 10 TR31.Binary.CompactExtra0005.groups TR31.Binary.CompactExtra0005.valid)) (.cut ⟨0,0,7,0,0,[]⟩
    (.pro 21) .bc)) (.cut ⟨0,0,12,0,0,[]⟩
    (.pro 24) .bc)) .bc)) (.cut ⟨1,0,45,0,0,[0,2]⟩
    (.cut ⟨5,0,4,0,0,[7]⟩
    (.cut ⟨6,0,0,0,0,[7]⟩
    (.cut ⟨5,0,0,0,0,[7]⟩
    (.cut ⟨4,0,0,0,0,[7]⟩
    (.num 4 10 TR31.Binary.CompactExtra0052.groups TR31.Binary.CompactExtra0052.valid) (.pro 3)) (.cut ⟨0,0,5,0,0,[]⟩
    (.pro 21) .bc)) (.cut ⟨0,0,10,0,0,[]⟩
    (.pro 24) .bc)) (.cut ⟨0,0,15,0,0,[]⟩
    (.cut ⟨0,0,5,0,0,[]⟩
    (.pro 24) .bc) .bc)) (.cut ⟨0,0,22,0,0,[13]⟩
    (.cut ⟨0,0,18,0,0,[12]⟩
    (.cut ⟨0,0,15,0,0,[11]⟩
    (.cut ⟨0,0,11,0,0,[10]⟩
    (.pro 5) .bc) .bc) .bc) .bc)))
    (.dual (.cut ⟨2,0,61,0,2,[13]⟩
    (.cut ⟨6,0,1,0,0,[9]⟩
    (.cut ⟨7,0,1,0,0,[]⟩
    (.cut ⟨5,0,7,0,0,[]⟩
    (.cut ⟨5,0,0,0,0,[]⟩
    (.cut ⟨4,0,0,0,0,[]⟩
    (.num 4 10 TR31.Binary.CompactExtra0053.groups TR31.Binary.CompactExtra0053.valid) (.pro 21)) (.cut ⟨0,0,4,0,0,[]⟩
    (.pro 21) .bc)) (.cut ⟨0,0,12,0,0,[]⟩
    (.cut ⟨0,0,4,0,0,[]⟩
    (.pro 21) .bc) .bc)) (.num 3 13 TR31.Binary.CompactExtra0073.groups TR31.Binary.CompactExtra0073.valid)) (.cut ⟨0,0,18,0,0,[]⟩
    (.cut ⟨0,0,6,0,0,[]⟩
    (.pro 27) .bc) .bc)) (.cut ⟨0,0,26,0,2,[0]⟩
    (.cut ⟨0,0,21,0,0,[0,0]⟩
    (.cut ⟨0,0,17,0,0,[0,0]⟩
    (.cut ⟨0,0,15,0,0,[0,0]⟩
    (.cut ⟨0,0,5,0,0,[0,0]⟩
    (.pro 6) .bc) .bc) .bc) .bc) .bc))) := by decide +kernel

theorem r_5_17_102 (rules : Rules) (e : Extra Node.promoteCheck) (pr : Prior 5 17) : Goal 5 17 102 :=
  fastProve rules e (fun _ => pr) test_r_5_17_102

end TR31.Forest.CompactExtra
