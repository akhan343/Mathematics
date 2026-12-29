module
public import TR31.Compact.Block000
public import TR31.Compact.Block031
public import TR31.Compact.Block069
public import TR31.Compact.Block086
public import TR31.Compact.Block103
public import TR31.Compact.Block151
public import TR31.Compact.Block180
public import TR31.Compact.Block193
public import TR31.Compact.Block203
public import TR31.Forest
public import TR31.ForestFast
public import TR31.NodePromoteCheck

/- Emitted by code/orbit/forest.py. -/
@[expose] public section
namespace TR31.Forest.Compact
set_option maxRecDepth 85000
set_option maxHeartbeats 150000000
set_option Elab.async false

private theorem test_r_5_19_163 : fastRoot Node.promoteCheck 5 19 163 120 43 0
    ⟨5,18,120,43,0,0,[]⟩ ⟨14,18,43,120,0,0,[]⟩
    (.cut ⟨36,0,0,0,0,[]⟩
    (.cut ⟨30,0,0,0,0,[]⟩
    (.cut ⟨24,0,0,0,0,[]⟩
    (.cut ⟨0,71,0,0,0,[]⟩
    (.cut ⟨14,6,0,0,0,[]⟩
    (.cut ⟨12,1,0,0,0,[]⟩
    (.cut ⟨4,20,0,7,0,[]⟩
    (.cut ⟨0,24,0,0,0,[]⟩
    (.num 5 10 TR31.Binary.Compact0158.groups TR31.Binary.Compact0158.valid) .bc) (.num 4 11 TR31.Binary.Compact0182.groups TR31.Binary.Compact0182.valid)) (.cut ⟨2,0,1,0,0,[]⟩
    (.cut ⟨4,0,1,0,0,[]⟩
    (.num 4 10 TR31.Binary.Compact0092.groups TR31.Binary.Compact0092.valid) (.num 3 10 TR31.Binary.Compact0018.groups TR31.Binary.Compact0018.valid)) (.cut ⟨0,0,11,0,0,[]⟩
    (.pro 21) .bc))) (.cut ⟨0,6,16,0,0,[]⟩
    (.pro 32) .bc)) .bc) (.cut ⟨4,0,7,0,0,[]⟩
    (.cut ⟨4,0,18,0,0,[]⟩
    (.cut ⟨5,0,3,0,0,[]⟩
    (.cut ⟨0,13,2,4,0,[]⟩
    (.pro 28) (.num 3 11 TR31.Binary.Compact0033.groups TR31.Binary.Compact0033.valid)) (.cut ⟨0,0,12,0,0,[]⟩
    (.cut ⟨0,0,2,0,0,[]⟩
    (.pro 21) .bc) .bc)) (.cut ⟨0,0,16,0,0,[]⟩
    (.cut ⟨0,0,13,0,0,[]⟩
    (.cut ⟨0,0,5,0,0,[]⟩
    (.pro 21) .bc) .bc) .bc)) (.pro 33))) (.cut ⟨3,0,54,0,0,[]⟩
    (.pro 11) (.cut ⟨0,0,26,0,0,[]⟩
    (.cut ⟨0,0,21,0,0,[]⟩
    (.cut ⟨0,0,17,0,0,[]⟩
    (.cut ⟨0,0,14,0,0,[]⟩
    (.pro 24) .bc) .bc) .bc) .bc))) (.cut ⟨1,0,84,0,0,[]⟩
    (.pro 12) (.cut ⟨0,0,32,0,0,[]⟩
    (.cut ⟨0,0,28,0,0,[]⟩
    (.cut ⟨0,0,23,0,0,[]⟩
    .bc .bc) .bc) .bc)))
    (.dual (.cut ⟨1,0,117,0,0,[]⟩
    (.cut ⟨7,1,1,0,0,[]⟩
    (.cut ⟨9,0,2,0,0,[]⟩
    (.cut ⟨7,3,0,0,0,[]⟩
    (.cut ⟨0,20,0,10,0,[]⟩
    (.pro 36) (.num 3 13 TR31.Binary.Compact0187.groups TR31.Binary.Compact0187.valid)) (.num 3 14 TR31.Binary.Compact0198.groups TR31.Binary.Compact0198.valid)) (.num 3 15 TR31.Binary.Compact0203.groups TR31.Binary.Compact0203.valid)) (.pro 13)) (.cut ⟨0,0,37,0,5,[]⟩
    (.cut ⟨0,0,23,0,0,[15]⟩
    (.cut ⟨0,0,25,0,0,[14]⟩
    (.cut ⟨0,0,23,0,0,[]⟩
    .bc .bc) .bc) .bc) .bc))) := by decide +kernel

theorem r_5_19_163 (rules : Rules) (e : Extra Node.promoteCheck) (pr : Prior 5 19) : Goal 5 19 163 :=
  fastProve rules e (fun _ => pr) test_r_5_19_163

private theorem test_r_5_19_164 : fastRoot Node.promoteCheck 5 19 164 119 43 1
    ⟨5,18,119,43,0,0,[([117,118,143,151,155,157,158,167,199,227,229,230,271,279,283,285,286,295,327,355,357,358,527,535,539,541,542,551,583,611,613,614,1039,1047,1051,1053,1054,1063,1095,1123,1125,1126,2063,2071,2075,2077,2078,2087,2119,2147,2149,2150,4111,4119,4123,4125,4126,4135,4167,4195,4197,4198,8207,8215,8219,8221,8222,8231,8263,8291,8293,8294,16399,16407,16411,16413,16414,16423,16455,16483,16485,16486,32783,32791,32795,32797,32798,32807,32839,32867,32869,32870,65551,65559,65563,65565,65566,65575,65607,65635,65637,65638,131087,131095,131099,131101,131102,131111,131143,131171,131173,131174],1)]⟩ ⟨14,18,43,119,0,0,[([262041,262042,262044,262057,262065,262072,262089,262097,262104,262113,262114,262116,262120,262128],1)]⟩
    (.cut ⟨33,9,0,3,0,[3]⟩
    (.cut ⟨26,14,0,2,0,[3]⟩
    (.cut ⟨23,2,0,0,0,[0]⟩
    (.cut ⟨17,10,0,0,0,[]⟩
    (.cut ⟨13,10,0,0,0,[]⟩
    (.cut ⟨7,20,0,7,0,[]⟩
    (.cut ⟨0,33,0,0,0,[]⟩
    (.cut ⟨0,24,0,0,0,[]⟩
    (.num 5 10 TR31.Binary.Compact0158.groups TR31.Binary.Compact0158.valid) .bc) .bc) (.cut ⟨0,0,0,0,0,[2]⟩
    (.cut ⟨0,8,0,0,0,[]⟩
    (.num 4 10 TR31.Binary.Compact0099.groups TR31.Binary.Compact0099.valid) .bc) .bc)) (.cut ⟨0,10,7,0,0,[]⟩
    (.pro 32) .bc)) (.cut ⟨0,10,19,0,0,[]⟩
    (.pro 4) .bc)) (.cut ⟨0,2,37,0,0,[0]⟩
    (.pro 10) (.cut ⟨0,0,23,0,0,[13]⟩
    (.cut ⟨0,0,19,0,0,[12]⟩
    (.pro 9) .bc) .bc))) (.cut ⟨0,2,59,0,0,[3,2]⟩
    (.cut ⟨8,0,0,0,0,[4]⟩
    (.cut ⟨0,15,0,0,0,[4]⟩
    (.cut ⟨6,0,0,0,0,[4]⟩
    (.cut ⟨5,0,0,0,0,[4]⟩
    (.cut ⟨4,0,1,0,0,[4]⟩
    (.num 4 10 TR31.Binary.Compact0078.groups TR31.Binary.Compact0078.valid) (.num 3 10 TR31.Binary.Compact0009.groups TR31.Binary.Compact0009.valid)) (.cut ⟨0,0,7,0,0,[]⟩
    (.pro 21) .bc)) (.num 3 12 TR31.Binary.Compact0112.groups TR31.Binary.Compact0112.valid)) .bc) (.num 3 14 TR31.Binary.Compact0195.groups TR31.Binary.Compact0195.valid)) .bc)) (.cut ⟨0,0,79,0,0,[0,2]⟩
    (.cut ⟨7,0,2,0,0,[5]⟩
    (.cut ⟨8,0,1,0,0,[5]⟩
    (.cut ⟨7,0,0,0,0,[5]⟩
    (.cut ⟨5,2,2,0,1,[5]⟩
    (.cut ⟨5,0,0,0,0,[5,6]⟩
    (.cut ⟨1,8,1,0,0,[5]⟩
    (.num 4 10 TR31.Binary.Compact0085.groups TR31.Binary.Compact0085.valid) (.num 3 10 TR31.Binary.Compact0001.groups TR31.Binary.Compact0001.valid)) (.cut ⟨0,0,2,0,0,[]⟩
    (.pro 21) .bc)) (.num 3 12 TR31.Binary.Compact0045.groups TR31.Binary.Compact0045.valid)) (.cut ⟨0,0,11,0,0,[]⟩
    (.pro 27) .bc)) (.num 3 14 TR31.Binary.Compact0196.groups TR31.Binary.Compact0196.valid)) (.cut ⟨0,0,22,0,0,[]⟩
    (.pro 33) .bc)) (.cut ⟨0,0,32,0,0,[15]⟩
    (.cut ⟨0,0,28,0,0,[14]⟩
    .bc .bc) .bc)))
    (.dual (.cut ⟨2,0,106,0,0,[3]⟩
    (.cut ⟨7,0,9,0,0,[3]⟩
    (.cut ⟨9,0,1,0,0,[]⟩
    (.cut ⟨8,0,1,0,0,[]⟩
    (.cut ⟨7,0,0,0,0,[]⟩
    (.cut ⟨5,3,0,0,0,[]⟩
    (.cut ⟨5,0,1,0,1,[]⟩
    (.cut ⟨0,11,0,1,0,[5]⟩
    (.num 4 10 TR31.Binary.Compact0086.groups TR31.Binary.Compact0086.valid) (.num 3 10 TR31.Binary.Compact0002.groups TR31.Binary.Compact0002.valid)) (.pro 3)) (.num 3 12 TR31.Binary.Compact0041.groups TR31.Binary.Compact0041.valid)) (.cut ⟨0,0,10,0,0,[]⟩
    (.pro 27) .bc)) (.num 3 14 TR31.Binary.Compact0195.groups TR31.Binary.Compact0195.valid)) (.cut ⟨0,0,20,0,0,[]⟩
    (.cut ⟨0,0,6,0,0,[]⟩
    (.pro 30) .bc) .bc)) (.cut ⟨0,0,26,0,0,[15]⟩
    (.pro 36) .bc)) (.cut ⟨0,0,36,0,6,[16]⟩
    (.cut ⟨0,0,20,0,0,[15,15]⟩
    (.cut ⟨0,0,23,0,0,[14,14]⟩
    (.cut ⟨0,0,22,0,0,[13]⟩
    (.cut ⟨0,0,18,0,0,[12]⟩
    (.pro 27) .bc) .bc) .bc) .bc) .bc))) := by decide +kernel

theorem r_5_19_164 (rules : Rules) (e : Extra Node.promoteCheck) (pr : Prior 5 19) : Goal 5 19 164 :=
  fastProve rules e (fun _ => pr) test_r_5_19_164

end TR31.Forest.Compact
