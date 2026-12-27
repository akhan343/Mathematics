module
public import RA18.SpinSharpMaps
public import RA18.SpinSharpT4
@[expose] public section
/-! Check every box using test 4. -/
noncomputable section
namespace RA18.Fourth.Spin.Sharp.T4
open Box Map Blend
set_option maxHeartbeats 20000000
set_option maxRecDepth 26000

private theorem signs_lowTest_0_0 :
    ∀ i j k r, 0 < scale t14_16 t1_2 t4_8 (tables0 i) j k r := by
  decide +kernel

private theorem signs_lowTest_0_1 :
    ∀ i j k r, 0 < scale t14_16 t1_2 t4_8 (tables1 i) j k r := by
  decide +kernel

theorem lowTest_0 : Covers lowTest ⟨14,16⟩ ⟨1,2⟩ ⟨4,8⟩ :=
  two lowTest_ok
    (terminal act14_16 act1_2 act4_8 signs_lowTest_0_0)
    (terminal act14_16 act1_2 act4_8 signs_lowTest_0_1)

private theorem signs_lowTest_1_0 :
    ∀ i j k r, 0 < scale t29_32 t3_4 t5_8 (tables0 i) j k r := by
  decide +kernel

private theorem signs_lowTest_1_1 :
    ∀ i j k r, 0 < scale t29_32 t3_4 t5_8 (tables1 i) j k r := by
  decide +kernel

theorem lowTest_1 : Covers lowTest ⟨29,32⟩ ⟨3,4⟩ ⟨5,8⟩ :=
  two lowTest_ok
    (terminal act29_32 act3_4 act5_8 signs_lowTest_1_0)
    (terminal act29_32 act3_4 act5_8 signs_lowTest_1_1)

private theorem signs_lowTest_2_0 :
    ∀ i j k r, 0 < scale t60_64 t3_4 t5_8 (tables0 i) j k r := by
  decide +kernel

private theorem signs_lowTest_2_1 :
    ∀ i j k r, 0 < scale t60_64 t3_4 t5_8 (tables1 i) j k r := by
  decide +kernel

theorem lowTest_2 : Covers lowTest ⟨60,64⟩ ⟨3,4⟩ ⟨5,8⟩ :=
  two lowTest_ok
    (terminal act60_64 act3_4 act5_8 signs_lowTest_2_0)
    (terminal act60_64 act3_4 act5_8 signs_lowTest_2_1)

end RA18.Fourth.Spin.Sharp.T4
