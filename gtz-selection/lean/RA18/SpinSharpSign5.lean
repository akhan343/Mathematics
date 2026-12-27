module
public import RA18.SpinSharpMaps
public import RA18.SpinSharpT5
@[expose] public section
/-! Check every box using test 5. -/
noncomputable section
namespace RA18.Fourth.Spin.Sharp.T5
open Box Map Blend
set_option maxHeartbeats 20000000
set_option maxRecDepth 26000

private theorem signs_lowTest_0_0 :
    ∀ i j k r, 0 < scale t30_32 t1_2 t4_8 (tables0 i) j k r := by
  decide +kernel

private theorem signs_lowTest_0_1 :
    ∀ i j k r, 0 < scale t30_32 t1_2 t4_8 (tables1 i) j k r := by
  decide +kernel

theorem lowTest_0 : Covers lowTest ⟨30,32⟩ ⟨1,2⟩ ⟨4,8⟩ :=
  two lowTest_ok
    (terminal act30_32 act1_2 act4_8 signs_lowTest_0_0)
    (terminal act30_32 act1_2 act4_8 signs_lowTest_0_1)

private theorem signs_lowTest_1_0 :
    ∀ i j k r, 0 < scale t61_64 t3_4 t5_8 (tables0 i) j k r := by
  decide +kernel

private theorem signs_lowTest_1_1 :
    ∀ i j k r, 0 < scale t61_64 t3_4 t5_8 (tables1 i) j k r := by
  decide +kernel

theorem lowTest_1 : Covers lowTest ⟨61,64⟩ ⟨3,4⟩ ⟨5,8⟩ :=
  two lowTest_ok
    (terminal act61_64 act3_4 act5_8 signs_lowTest_1_0)
    (terminal act61_64 act3_4 act5_8 signs_lowTest_1_1)

private theorem signs_lowTest_2_0 :
    ∀ i j k r, 0 < scale t62_64 t3_4 t5_8 (tables0 i) j k r := by
  decide +kernel

private theorem signs_lowTest_2_1 :
    ∀ i j k r, 0 < scale t62_64 t3_4 t5_8 (tables1 i) j k r := by
  decide +kernel

theorem lowTest_2 : Covers lowTest ⟨62,64⟩ ⟨3,4⟩ ⟨5,8⟩ :=
  two lowTest_ok
    (terminal act62_64 act3_4 act5_8 signs_lowTest_2_0)
    (terminal act62_64 act3_4 act5_8 signs_lowTest_2_1)

private theorem signs_lowTest_3_0 :
    ∀ i j k r, 0 < scale t126_128 t3_4 t5_8 (tables0 i) j k r := by
  decide +kernel

private theorem signs_lowTest_3_1 :
    ∀ i j k r, 0 < scale t126_128 t3_4 t5_8 (tables1 i) j k r := by
  decide +kernel

theorem lowTest_3 : Covers lowTest ⟨126,128⟩ ⟨3,4⟩ ⟨5,8⟩ :=
  two lowTest_ok
    (terminal act126_128 act3_4 act5_8 signs_lowTest_3_0)
    (terminal act126_128 act3_4 act5_8 signs_lowTest_3_1)

end RA18.Fourth.Spin.Sharp.T5
