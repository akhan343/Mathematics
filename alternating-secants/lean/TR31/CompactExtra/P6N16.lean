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

private theorem test_r_6_16_131 : fastRoot Node.promoteCheck 6 16 131 82 49 0
    ⟨6,15,82,49,0,0,[]⟩ ⟨10,15,49,82,0,0,[]⟩
    (.cut ⟨36,2,0,0,0,[]⟩
    (.cut ⟨26,2,0,0,0,[]⟩
    (.cut ⟨17,8,0,1,0,[]⟩
    (.cut ⟨0,55,0,2,0,[]⟩
    (.dual (.cut ⟨3,0,27,0,0,[]⟩
    .bc (.num 4 10 TR31.Binary.CompactExtra0051.groups TR31.Binary.CompactExtra0051.valid))) .bc) (.cut ⟨9,0,1,0,0,[3]⟩
    (.cut ⟨0,16,0,0,1,[]⟩
    (.pro 10) .bc) (.cut ⟨2,0,8,0,0,[]⟩
    (.num 4 10 TR31.Binary.CompactExtra0030.groups TR31.Binary.CompactExtra0030.valid) (.num 3 10 TR31.Binary.CompactExtra0006.groups TR31.Binary.CompactExtra0006.valid)))) (.cut ⟨12,0,0,0,0,[]⟩
    (.cut ⟨0,14,20,0,0,[]⟩
    (.pro 30) .bc) (.cut ⟨2,0,12,0,0,[]⟩
    (.cut ⟨4,0,0,0,0,[]⟩
    (.num 4 10 TR31.Binary.CompactExtra0031.groups TR31.Binary.CompactExtra0031.valid) (.num 3 10 TR31.Binary.CompactExtra0011.groups TR31.Binary.CompactExtra0011.valid)) (.num 3 11 TR31.Binary.CompactExtra0015.groups TR31.Binary.CompactExtra0015.valid)))) (.cut ⟨16,0,0,0,0,[]⟩
    (.cut ⟨0,18,42,0,2,[]⟩
    (.pro 10) (.cut ⟨0,0,33,0,0,[]⟩
    .bc .bc)) (.cut ⟨3,0,18,0,0,[]⟩
    (.cut ⟨4,0,0,0,0,[]⟩
    (.cut ⟨4,0,1,0,0,[]⟩
    (.num 4 10 TR31.Binary.CompactExtra0039.groups TR31.Binary.CompactExtra0039.valid) (.num 3 10 TR31.Binary.CompactExtra0011.groups TR31.Binary.CompactExtra0011.valid)) (.cut ⟨0,0,9,0,0,[]⟩
    (.pro 21) .bc)) (.num 3 12 TR31.Binary.CompactExtra0040.groups TR31.Binary.CompactExtra0040.valid))))
    (.dual (.cut ⟨21,0,0,0,0,[]⟩
    (.cut ⟨17,0,0,0,0,[]⟩
    (.cut ⟨11,7,0,3,39,[]⟩
    (.cut ⟨0,11,3,0,0,[5]⟩
    (.cut ⟨0,0,35,0,0,[]⟩
    .bc .bc) .bc) (.pro 8)) (.cut ⟨4,0,7,0,0,[]⟩
    (.cut ⟨4,0,4,0,0,[]⟩
    (.cut ⟨4,0,0,0,0,[]⟩
    (.num 4 10 TR31.Binary.CompactExtra0045.groups TR31.Binary.CompactExtra0045.valid) (.num 3 10 TR31.Binary.CompactExtra0008.groups TR31.Binary.CompactExtra0008.valid)) (.num 3 11 TR31.Binary.CompactExtra0017.groups TR31.Binary.CompactExtra0017.valid)) (.cut ⟨0,0,13,0,0,[]⟩
    (.cut ⟨0,0,7,0,0,[]⟩
    (.pro 21) .bc) .bc))) (.cut ⟨4,0,23,0,2,[]⟩
    (.cut ⟨5,0,0,0,0,[7]⟩
    (.cut ⟨5,0,0,0,0,[]⟩
    (.cut ⟨3,3,1,1,0,[]⟩
    (.num 4 10 TR31.Binary.CompactExtra0041.groups TR31.Binary.CompactExtra0041.valid) (.num 3 10 TR31.Binary.CompactExtra0010.groups TR31.Binary.CompactExtra0010.valid)) (.cut ⟨0,0,7,0,0,[]⟩
    (.pro 21) .bc)) (.cut ⟨0,0,12,0,0,[]⟩
    (.cut ⟨0,0,2,0,0,[]⟩
    (.pro 21) .bc) .bc)) (.num 3 13 TR31.Binary.CompactExtra0074.groups TR31.Binary.CompactExtra0074.valid)))) := by decide +kernel

theorem r_6_16_131 (rules : Rules) (e : Extra Node.promoteCheck) (pr : Prior 6 16) : Goal 6 16 131 :=
  fastProve rules e (fun _ => pr) test_r_6_16_131

private theorem test_r_6_16_132 : fastRoot Node.promoteCheck 6 16 132 82 50 0
    ⟨6,15,81,50,0,0,[([125,126,159,175,183,187,189,190,287,303,311,315,317,318,543,559,567,571,573,574,1055,1071,1079,1083,1085,1086,2079,2095,2103,2107,2109,2110,4127,4143,4151,4155,4157,4158,8223,8239,8247,8251,8253,8254,16415,16431,16439,16443,16445,16446],1)]⟩ ⟨10,15,49,82,0,0,[([9213,9214,16895,17151,17279,17343,17375,17391,17399,17403,17405,17406],1)]⟩
    (.cut ⟨33,12,0,3,0,[0]⟩
    (.cut ⟨26,2,0,0,0,[]⟩
    (.cut ⟨17,8,0,2,0,[]⟩
    (.cut ⟨0,54,0,0,0,[]⟩
    (.dual (.cut ⟨5,0,17,0,0,[]⟩
    (.num 5 10 TR31.Binary.CompactExtra0062.groups TR31.Binary.CompactExtra0062.valid) (.num 4 10 TR31.Binary.CompactExtra0050.groups TR31.Binary.CompactExtra0050.valid))) .bc) (.cut ⟨9,0,0,0,0,[3]⟩
    (.cut ⟨0,15,5,0,0,[]⟩
    (.pro 25) .bc) (.cut ⟨3,0,4,0,0,[]⟩
    (.num 4 10 TR31.Binary.CompactExtra0036.groups TR31.Binary.CompactExtra0036.valid) (.num 3 10 TR31.Binary.CompactExtra0007.groups TR31.Binary.CompactExtra0007.valid)))) (.cut ⟨12,0,0,0,0,[]⟩
    (.cut ⟨0,14,22,0,0,[]⟩
    (.pro 30) .bc) (.cut ⟨2,0,12,0,0,[]⟩
    (.cut ⟨4,0,0,0,0,[]⟩
    (.num 4 10 TR31.Binary.CompactExtra0031.groups TR31.Binary.CompactExtra0031.valid) (.num 3 10 TR31.Binary.CompactExtra0011.groups TR31.Binary.CompactExtra0011.valid)) (.num 3 11 TR31.Binary.CompactExtra0015.groups TR31.Binary.CompactExtra0015.valid)))) (.cut ⟨15,0,0,0,0,[0,3]⟩
    (.cut ⟨0,13,48,0,0,[]⟩
    (.cut ⟨9,0,0,0,0,[]⟩
    (.cut ⟨0,18,0,0,0,[]⟩
    (.num 5 10 TR31.Binary.CompactExtra0068.groups TR31.Binary.CompactExtra0068.valid) .bc) (.cut ⟨2,0,6,0,0,[]⟩
    (.num 4 10 TR31.Binary.CompactExtra0033.groups TR31.Binary.CompactExtra0033.valid) (.num 3 10 TR31.Binary.CompactExtra0003.groups TR31.Binary.CompactExtra0003.valid))) .bc) (.cut ⟨3,0,14,0,0,[0]⟩
    (.cut ⟨4,0,3,0,0,[4]⟩
    (.cut ⟨4,0,0,0,0,[4]⟩
    (.num 4 10 TR31.Binary.CompactExtra0046.groups TR31.Binary.CompactExtra0046.valid) (.num 3 10 TR31.Binary.CompactExtra0005.groups TR31.Binary.CompactExtra0005.valid)) (.num 3 11 TR31.Binary.CompactExtra0016.groups TR31.Binary.CompactExtra0016.valid)) (.num 3 12 TR31.Binary.CompactExtra0054.groups TR31.Binary.CompactExtra0054.valid))))
    (.dual (.cut ⟨20,0,0,0,34,[0]⟩
    (.cut ⟨11,0,5,0,1,[0,7]⟩
    (.cut ⟨13,0,0,0,0,[0,6]⟩
    (.cut ⟨0,7,42,0,0,[0]⟩
    (.cut ⟨5,6,0,3,0,[0]⟩
    .bc (.pro 12)) .bc) (.cut ⟨3,0,4,0,0,[]⟩
    (.cut ⟨4,0,0,0,0,[]⟩
    (.num 4 10 TR31.Binary.CompactExtra0044.groups TR31.Binary.CompactExtra0044.valid) (.num 3 10 TR31.Binary.CompactExtra0011.groups TR31.Binary.CompactExtra0011.valid)) (.num 3 11 TR31.Binary.CompactExtra0014.groups TR31.Binary.CompactExtra0014.valid))) (.cut ⟨0,0,39,0,0,[11]⟩
    (.cut ⟨2,0,18,0,0,[]⟩
    (.pro 7) (.num 3 11 TR31.Binary.CompactExtra0019.groups TR31.Binary.CompactExtra0019.valid)) .bc)) (.cut ⟨3,0,23,0,0,[12]⟩
    (.cut ⟨5,0,1,0,0,[]⟩
    (.cut ⟨5,0,1,0,0,[]⟩
    (.cut ⟨4,0,1,0,0,[]⟩
    (.num 4 10 TR31.Binary.CompactExtra0047.groups TR31.Binary.CompactExtra0047.valid) (.num 3 10 TR31.Binary.CompactExtra0005.groups TR31.Binary.CompactExtra0005.valid)) (.cut ⟨0,0,8,0,0,[]⟩
    (.pro 21) .bc)) (.cut ⟨0,0,12,0,0,[]⟩
    (.pro 3) .bc)) (.cut ⟨0,0,17,0,0,[]⟩
    (.cut ⟨0,0,14,0,0,[]⟩
    (.cut ⟨0,0,9,0,0,[]⟩
    (.pro 21) .bc) .bc) .bc)))) := by decide +kernel

theorem r_6_16_132 (rules : Rules) (e : Extra Node.promoteCheck) (pr : Prior 6 16) : Goal 6 16 132 :=
  fastProve rules e (fun _ => pr) test_r_6_16_132

end TR31.Forest.CompactExtra
