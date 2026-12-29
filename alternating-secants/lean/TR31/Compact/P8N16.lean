module
public import TR31.Compact.Block031
public import TR31.Compact.Block051
public import TR31.Compact.Block086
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

private theorem test_r_8_16_198 : fastRoot Node.promoteCheck 8 16 198 99 99 0
    ⟨8,15,99,99,0,0,[]⟩ ⟨8,15,99,99,0,0,[]⟩
    (.dual (.cut ⟨39,0,96,0,0,[]⟩
    (.cut ⟨32,0,2,0,0,[]⟩
    (.dual (.cut ⟨8,0,63,0,0,[]⟩
    (.cut ⟨9,0,8,0,0,[]⟩
    (.dual (.cut ⟨7,0,0,0,2,[]⟩
    (.num 5 10 TR31.Binary.Compact0174.groups TR31.Binary.Compact0174.valid) (.num 4 10 TR31.Binary.Compact0050.groups TR31.Binary.Compact0050.valid))) (.cut ⟨2,0,19,0,0,[]⟩
    (.pro 5) (.num 4 10 TR31.Binary.Compact0037.groups TR31.Binary.Compact0037.valid))) (.cut ⟨0,0,54,0,14,[]⟩
    (.cut ⟨5,0,0,0,0,[4]⟩
    (.num 5 10 TR31.Binary.Compact0053.groups TR31.Binary.Compact0053.valid) (.num 4 10 TR31.Binary.Compact0102.groups TR31.Binary.Compact0102.valid)) .bc))) (.cut ⟨10,0,30,0,0,[]⟩
    (.cut ⟨12,0,0,0,0,[]⟩
    (.dual (.cut ⟨8,0,0,0,0,[]⟩
    (.num 5 10 TR31.Binary.Compact0136.groups TR31.Binary.Compact0136.valid) (.num 4 10 TR31.Binary.Compact0098.groups TR31.Binary.Compact0098.valid))) (.cut ⟨7,0,0,0,0,[]⟩
    (.num 5 10 TR31.Binary.Compact0135.groups TR31.Binary.Compact0135.valid) (.num 4 10 TR31.Binary.Compact0054.groups TR31.Binary.Compact0054.valid))) (.cut ⟨10,0,0,0,0,[]⟩
    .bc (.pro 28)))) (.cut ⟨6,0,140,0,3,[]⟩
    (.cut ⟨13,0,7,0,0,[5]⟩
    (.cut ⟨12,0,3,0,0,[]⟩
    (.dual (.cut ⟨8,0,0,0,0,[]⟩
    (.num 5 10 TR31.Binary.Compact0180.groups TR31.Binary.Compact0180.valid) (.pro 24))) (.cut ⟨7,0,0,0,0,[]⟩
    (.num 5 10 TR31.Binary.Compact0144.groups TR31.Binary.Compact0144.valid) (.num 4 10 TR31.Binary.Compact0054.groups TR31.Binary.Compact0054.valid))) (.cut ⟨0,0,30,0,0,[]⟩
    (.pro 30) .bc)) (.cut ⟨0,0,84,0,42,[]⟩
    (.cut ⟨0,0,1,0,1,[5]⟩
    (.cut ⟨6,0,11,0,0,[4]⟩
    (.num 5 10 TR31.Binary.Compact0152.groups TR31.Binary.Compact0152.valid) (.num 4 10 TR31.Binary.Compact0101.groups TR31.Binary.Compact0101.valid)) .bc) .bc))))
    (.dual (.cut ⟨39,0,96,0,0,[]⟩
    (.cut ⟨32,0,2,0,0,[]⟩
    (.dual (.cut ⟨8,0,63,0,0,[]⟩
    (.cut ⟨9,0,8,0,0,[]⟩
    (.dual (.cut ⟨7,0,0,0,2,[]⟩
    (.num 5 10 TR31.Binary.Compact0174.groups TR31.Binary.Compact0174.valid) (.num 4 10 TR31.Binary.Compact0050.groups TR31.Binary.Compact0050.valid))) (.cut ⟨2,0,19,0,0,[]⟩
    (.pro 5) (.num 4 10 TR31.Binary.Compact0037.groups TR31.Binary.Compact0037.valid))) (.cut ⟨0,0,54,0,14,[]⟩
    (.cut ⟨5,0,0,0,0,[4]⟩
    (.num 5 10 TR31.Binary.Compact0053.groups TR31.Binary.Compact0053.valid) (.num 4 10 TR31.Binary.Compact0102.groups TR31.Binary.Compact0102.valid)) .bc))) (.cut ⟨10,0,30,0,0,[]⟩
    (.cut ⟨12,0,0,0,0,[]⟩
    (.dual (.cut ⟨8,0,0,0,0,[]⟩
    (.num 5 10 TR31.Binary.Compact0136.groups TR31.Binary.Compact0136.valid) (.num 4 10 TR31.Binary.Compact0098.groups TR31.Binary.Compact0098.valid))) (.cut ⟨7,0,0,0,0,[]⟩
    (.num 5 10 TR31.Binary.Compact0135.groups TR31.Binary.Compact0135.valid) (.num 4 10 TR31.Binary.Compact0054.groups TR31.Binary.Compact0054.valid))) (.cut ⟨10,0,0,0,0,[]⟩
    .bc (.pro 28)))) (.cut ⟨6,0,140,0,3,[]⟩
    (.cut ⟨13,0,7,0,0,[5]⟩
    (.cut ⟨12,0,3,0,0,[]⟩
    (.dual (.cut ⟨8,0,0,0,0,[]⟩
    (.num 5 10 TR31.Binary.Compact0180.groups TR31.Binary.Compact0180.valid) (.pro 24))) (.cut ⟨7,0,0,0,0,[]⟩
    (.num 5 10 TR31.Binary.Compact0144.groups TR31.Binary.Compact0144.valid) (.num 4 10 TR31.Binary.Compact0054.groups TR31.Binary.Compact0054.valid))) (.cut ⟨0,0,30,0,0,[]⟩
    (.pro 30) .bc)) (.cut ⟨0,0,84,0,42,[]⟩
    (.cut ⟨0,0,1,0,1,[5]⟩
    (.cut ⟨6,0,11,0,0,[4]⟩
    (.num 5 10 TR31.Binary.Compact0152.groups TR31.Binary.Compact0152.valid) (.num 4 10 TR31.Binary.Compact0101.groups TR31.Binary.Compact0101.valid)) .bc) .bc)))) := by decide +kernel

theorem r_8_16_198 (rules : Rules) (e : Extra Node.promoteCheck) (pr : Prior 8 16) : Goal 8 16 198 :=
  fastProve rules e (fun _ => pr) test_r_8_16_198

end TR31.Forest.Compact
