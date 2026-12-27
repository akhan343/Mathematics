module
public import RA18.SpinSharpMaps
public import RA18.SpinSharpT2
@[expose] public section
/-! Check every box using test 2. -/
noncomputable section
namespace RA18.Fourth.Spin.Sharp.T2
open Box Map Blend
set_option maxHeartbeats 20000000
set_option maxRecDepth 26000

private theorem signs_lowTest_0_0 :
    ∀ i j k r, 0 < scale t0_2 t1_2 t1_2 (tables0 i) j k r := by
  decide +kernel

theorem lowTest_0 : Covers lowTest ⟨0,2⟩ ⟨1,2⟩ ⟨1,2⟩ :=
  one lowTest_ok
    (terminal act0_2 act1_2 act1_2 signs_lowTest_0_0)

private theorem signs_lowTest_1_0 :
    ∀ i j k r, 0 < scale t2_4 t1_2 t4_8 (tables0 i) j k r := by
  decide +kernel

theorem lowTest_1 : Covers lowTest ⟨2,4⟩ ⟨1,2⟩ ⟨4,8⟩ :=
  one lowTest_ok
    (terminal act2_4 act1_2 act4_8 signs_lowTest_1_0)

private theorem signs_lowTest_2_0 :
    ∀ i j k r, 0 < scale t2_4 t3_4 t5_8 (tables0 i) j k r := by
  decide +kernel

theorem lowTest_2 : Covers lowTest ⟨2,4⟩ ⟨3,4⟩ ⟨5,8⟩ :=
  one lowTest_ok
    (terminal act2_4 act3_4 act5_8 signs_lowTest_2_0)

private theorem signs_lowTest_3_0 :
    ∀ i j k r, 0 < scale t12_16 t3_4 t5_8 (tables0 i) j k r := by
  decide +kernel

theorem lowTest_3 : Covers lowTest ⟨12,16⟩ ⟨3,4⟩ ⟨5,8⟩ :=
  one lowTest_ok
    (terminal act12_16 act3_4 act5_8 signs_lowTest_3_0)

private theorem signs_lowTest_4_0 :
    ∀ i j k r, 0 < scale t2_4 t1_2 t3_4 (tables0 i) j k r := by
  decide +kernel

theorem lowTest_4 : Covers lowTest ⟨2,4⟩ ⟨1,2⟩ ⟨3,4⟩ :=
  one lowTest_ok
    (terminal act2_4 act1_2 act3_4 signs_lowTest_4_0)

private theorem signs_lowTest_5_0 :
    ∀ i j k r, 0 < scale t3_4 t1_2 t3_4 (tables0 i) j k r := by
  decide +kernel

theorem lowTest_5 : Covers lowTest ⟨3,4⟩ ⟨1,2⟩ ⟨3,4⟩ :=
  one lowTest_ok
    (terminal act3_4 act1_2 act3_4 signs_lowTest_5_0)

end RA18.Fourth.Spin.Sharp.T2
