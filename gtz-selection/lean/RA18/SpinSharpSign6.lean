module
public import RA18.SpinSharpMaps
public import RA18.SpinSharpT6
@[expose] public section
/-! Check every box using test 6. -/
noncomputable section
namespace RA18.Fourth.Spin.Sharp.T6
open Box Map Blend
set_option maxHeartbeats 20000000
set_option maxRecDepth 26000

private theorem signs_lowTest_0_0 :
    ∀ i j k r, 0 < scale t0_1 t0_1 t0_2 (tables0 i) j k r := by
  decide +kernel

private theorem signs_lowTest_0_1 :
    ∀ i j k r, 0 < scale t0_1 t0_1 t0_2 (tables1 i) j k r := by
  decide +kernel

theorem lowTest_0 : Covers lowTest ⟨0,1⟩ ⟨0,1⟩ ⟨0,2⟩ :=
  two lowTest_ok
    (terminal act0_1 act0_1 act0_2 signs_lowTest_0_0)
    (terminal act0_1 act0_1 act0_2 signs_lowTest_0_1)

private theorem signs_lowTest_1_0 :
    ∀ i j k r, 0 < scale t0_1 t0_2 t1_2 (tables0 i) j k r := by
  decide +kernel

private theorem signs_lowTest_1_1 :
    ∀ i j k r, 0 < scale t0_1 t0_2 t1_2 (tables1 i) j k r := by
  decide +kernel

theorem lowTest_1 : Covers lowTest ⟨0,1⟩ ⟨0,2⟩ ⟨1,2⟩ :=
  two lowTest_ok
    (terminal act0_1 act0_2 act1_2 signs_lowTest_1_0)
    (terminal act0_1 act0_2 act1_2 signs_lowTest_1_1)

private theorem signs_lowTest_2_0 :
    ∀ i j k r, 0 < scale t31_32 t1_2 t4_8 (tables0 i) j k r := by
  decide +kernel

private theorem signs_lowTest_2_1 :
    ∀ i j k r, 0 < scale t31_32 t1_2 t4_8 (tables1 i) j k r := by
  decide +kernel

theorem lowTest_2 : Covers lowTest ⟨31,32⟩ ⟨1,2⟩ ⟨4,8⟩ :=
  two lowTest_ok
    (terminal act31_32 act1_2 act4_8 signs_lowTest_2_0)
    (terminal act31_32 act1_2 act4_8 signs_lowTest_2_1)

private theorem signs_lowTest_3_0 :
    ∀ i j k r, 0 < scale t1_2 t2_4 t5_8 (tables0 i) j k r := by
  decide +kernel

private theorem signs_lowTest_3_1 :
    ∀ i j k r, 0 < scale t1_2 t2_4 t5_8 (tables1 i) j k r := by
  decide +kernel

theorem lowTest_3 : Covers lowTest ⟨1,2⟩ ⟨2,4⟩ ⟨5,8⟩ :=
  two lowTest_ok
    (terminal act1_2 act2_4 act5_8 signs_lowTest_3_0)
    (terminal act1_2 act2_4 act5_8 signs_lowTest_3_1)

private theorem signs_lowTest_4_0 :
    ∀ i j k r, 0 < scale t127_128 t3_4 t5_8 (tables0 i) j k r := by
  decide +kernel

private theorem signs_lowTest_4_1 :
    ∀ i j k r, 0 < scale t127_128 t3_4 t5_8 (tables1 i) j k r := by
  decide +kernel

theorem lowTest_4 : Covers lowTest ⟨127,128⟩ ⟨3,4⟩ ⟨5,8⟩ :=
  two lowTest_ok
    (terminal act127_128 act3_4 act5_8 signs_lowTest_4_0)
    (terminal act127_128 act3_4 act5_8 signs_lowTest_4_1)

end RA18.Fourth.Spin.Sharp.T6
