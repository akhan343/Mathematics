module
public import RA18.SpinSharpMaps
public import RA18.SpinSharpT9
@[expose] public section
/-! Check every box using test 9. -/
noncomputable section
namespace RA18.Fourth.Spin.Sharp.T9
open Box Map Blend
set_option maxHeartbeats 20000000
set_option maxRecDepth 26000

private theorem signs_mediumTest_0_0 :
    ∀ i j k r, 0 < scale t0_1 t0_1 t0_2 (tables0 i) j k r := by
  decide +kernel

private theorem signs_mediumTest_0_1 :
    ∀ i j k r, 0 < scale t0_1 t0_1 t0_2 (tables1 i) j k r := by
  decide +kernel

theorem mediumTest_0 : Covers (Cube mediumTest) ⟨0,1⟩ ⟨0,1⟩ ⟨0,2⟩ :=
  two mediumTest_ok
    (terminal act0_1 act0_1 act0_2 signs_mediumTest_0_0)
    (terminal act0_1 act0_1 act0_2 signs_mediumTest_0_1)

private theorem signs_mediumTest_1_0 :
    ∀ i j k r, 0 < scale t0_1 t0_2 t1_2 (tables0 i) j k r := by
  decide +kernel

private theorem signs_mediumTest_1_1 :
    ∀ i j k r, 0 < scale t0_1 t0_2 t1_2 (tables1 i) j k r := by
  decide +kernel

theorem mediumTest_1 : Covers (Cube mediumTest) ⟨0,1⟩ ⟨0,2⟩ ⟨1,2⟩ :=
  two mediumTest_ok
    (terminal act0_1 act0_2 act1_2 signs_mediumTest_1_0)
    (terminal act0_1 act0_2 act1_2 signs_mediumTest_1_1)

private theorem signs_mediumTest_2_0 :
    ∀ i j k r, 0 < scale t3_4 t2_4 t1_2 (tables0 i) j k r := by
  decide +kernel

private theorem signs_mediumTest_2_1 :
    ∀ i j k r, 0 < scale t3_4 t2_4 t1_2 (tables1 i) j k r := by
  decide +kernel

theorem mediumTest_2 : Covers (Cube mediumTest) ⟨3,4⟩ ⟨2,4⟩ ⟨1,2⟩ :=
  two mediumTest_ok
    (terminal act3_4 act2_4 act1_2 signs_mediumTest_2_0)
    (terminal act3_4 act2_4 act1_2 signs_mediumTest_2_1)

private theorem signs_mediumTest_3_0 :
    ∀ i j k r, 0 < scale t15_16 t3_4 t4_8 (tables0 i) j k r := by
  decide +kernel

private theorem signs_mediumTest_3_1 :
    ∀ i j k r, 0 < scale t15_16 t3_4 t4_8 (tables1 i) j k r := by
  decide +kernel

theorem mediumTest_3 : Covers (Cube mediumTest) ⟨15,16⟩ ⟨3,4⟩ ⟨4,8⟩ :=
  two mediumTest_ok
    (terminal act15_16 act3_4 act4_8 signs_mediumTest_3_0)
    (terminal act15_16 act3_4 act4_8 signs_mediumTest_3_1)

private theorem signs_mediumTest_4_0 :
    ∀ i j k r, 0 < scale t15_16 t3_4 t5_8 (tables0 i) j k r := by
  decide +kernel

private theorem signs_mediumTest_4_1 :
    ∀ i j k r, 0 < scale t15_16 t3_4 t5_8 (tables1 i) j k r := by
  decide +kernel

theorem mediumTest_4 : Covers (Cube mediumTest) ⟨15,16⟩ ⟨3,4⟩ ⟨5,8⟩ :=
  two mediumTest_ok
    (terminal act15_16 act3_4 act5_8 signs_mediumTest_4_0)
    (terminal act15_16 act3_4 act5_8 signs_mediumTest_4_1)

end RA18.Fourth.Spin.Sharp.T9
