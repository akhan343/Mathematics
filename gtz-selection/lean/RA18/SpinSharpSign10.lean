module
public import RA18.SpinSharpMaps
public import RA18.SpinSharpT10
@[expose] public section
/-! Check every box using test 10. -/
noncomputable section
namespace RA18.Fourth.Spin.Sharp.T10
open Box Map Blend
set_option maxHeartbeats 20000000
set_option maxRecDepth 26000

private theorem signs_mediumTest_0_0 :
    ∀ i j k r, 0 < scale t14_16 t3_4 t4_8 (tables0 i) j k r := by
  decide +kernel

private theorem signs_mediumTest_0_1 :
    ∀ i j k r, 0 < scale t14_16 t3_4 t4_8 (tables1 i) j k r := by
  decide +kernel

theorem mediumTest_0 : Covers (Cube mediumTest) ⟨14,16⟩ ⟨3,4⟩ ⟨4,8⟩ :=
  two mediumTest_ok
    (terminal act14_16 act3_4 act4_8 signs_mediumTest_0_0)
    (terminal act14_16 act3_4 act4_8 signs_mediumTest_0_1)

private theorem signs_mediumTest_1_0 :
    ∀ i j k r, 0 < scale t14_16 t7_8 t10_16 (tables0 i) j k r := by
  decide +kernel

private theorem signs_mediumTest_1_1 :
    ∀ i j k r, 0 < scale t14_16 t7_8 t10_16 (tables1 i) j k r := by
  decide +kernel

theorem mediumTest_1 : Covers (Cube mediumTest) ⟨14,16⟩ ⟨7,8⟩ ⟨10,16⟩ :=
  two mediumTest_ok
    (terminal act14_16 act7_8 act10_16 signs_mediumTest_1_0)
    (terminal act14_16 act7_8 act10_16 signs_mediumTest_1_1)

private theorem signs_mediumTest_2_0 :
    ∀ i j k r, 0 < scale t14_16 t3_4 t22_32 (tables0 i) j k r := by
  decide +kernel

private theorem signs_mediumTest_2_1 :
    ∀ i j k r, 0 < scale t14_16 t3_4 t22_32 (tables1 i) j k r := by
  decide +kernel

theorem mediumTest_2 : Covers (Cube mediumTest) ⟨14,16⟩ ⟨3,4⟩ ⟨22,32⟩ :=
  two mediumTest_ok
    (terminal act14_16 act3_4 act22_32 signs_mediumTest_2_0)
    (terminal act14_16 act3_4 act22_32 signs_mediumTest_2_1)

end RA18.Fourth.Spin.Sharp.T10
