module
public import RA18.SpinSharpMaps
public import RA18.SpinSharpT3
@[expose] public section
/-! Check every box using test 3. -/
noncomputable section
namespace RA18.Fourth.Spin.Sharp.T3
open Box Map Blend
set_option maxHeartbeats 20000000
set_option maxRecDepth 26000

private theorem signs_lowTest_0_0 :
    ∀ i j k r, 0 < scale t6_8 t1_2 t4_8 (tables0 i) j k r := by
  decide +kernel

private theorem signs_lowTest_0_1 :
    ∀ i j k r, 0 < scale t6_8 t1_2 t4_8 (tables1 i) j k r := by
  decide +kernel

theorem lowTest_0 : Covers lowTest ⟨6,8⟩ ⟨1,2⟩ ⟨4,8⟩ :=
  two lowTest_ok
    (terminal act6_8 act1_2 act4_8 signs_lowTest_0_0)
    (terminal act6_8 act1_2 act4_8 signs_lowTest_0_1)

private theorem signs_lowTest_1_0 :
    ∀ i j k r, 0 < scale t13_16 t3_4 t5_8 (tables0 i) j k r := by
  decide +kernel

private theorem signs_lowTest_1_1 :
    ∀ i j k r, 0 < scale t13_16 t3_4 t5_8 (tables1 i) j k r := by
  decide +kernel

theorem lowTest_1 : Covers lowTest ⟨13,16⟩ ⟨3,4⟩ ⟨5,8⟩ :=
  two lowTest_ok
    (terminal act13_16 act3_4 act5_8 signs_lowTest_1_0)
    (terminal act13_16 act3_4 act5_8 signs_lowTest_1_1)

private theorem signs_lowTest_2_0 :
    ∀ i j k r, 0 < scale t28_32 t3_4 t5_8 (tables0 i) j k r := by
  decide +kernel

private theorem signs_lowTest_2_1 :
    ∀ i j k r, 0 < scale t28_32 t3_4 t5_8 (tables1 i) j k r := by
  decide +kernel

theorem lowTest_2 : Covers lowTest ⟨28,32⟩ ⟨3,4⟩ ⟨5,8⟩ :=
  two lowTest_ok
    (terminal act28_32 act3_4 act5_8 signs_lowTest_2_0)
    (terminal act28_32 act3_4 act5_8 signs_lowTest_2_1)

end RA18.Fourth.Spin.Sharp.T3
