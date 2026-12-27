module
public import RA18.SpinSharpMaps
public import RA18.SpinSharpT8
@[expose] public section
/-! Check every box using test 8. -/
noncomputable section
namespace RA18.Fourth.Spin.Sharp.T8
open Box Map Blend
set_option maxHeartbeats 20000000
set_option maxRecDepth 26000

private theorem signs_mediumTest_0_0 :
    ∀ i j k r, 0 < scale t13_16 t30_32 t5_8 (tables0 i) j k r := by
  decide +kernel

private theorem signs_mediumTest_0_1 :
    ∀ i j k r, 0 < scale t13_16 t30_32 t5_8 (tables1 i) j k r := by
  decide +kernel

theorem mediumTest_0 : Covers (Cube mediumTest) ⟨13,16⟩ ⟨30,32⟩ ⟨5,8⟩ :=
  two mediumTest_ok
    (terminal act13_16 act30_32 act5_8 signs_mediumTest_0_0)
    (terminal act13_16 act30_32 act5_8 signs_mediumTest_0_1)

private theorem signs_mediumTest_1_0 :
    ∀ i j k r, 0 < scale t13_16 t62_64 t5_8 (tables0 i) j k r := by
  decide +kernel

private theorem signs_mediumTest_1_1 :
    ∀ i j k r, 0 < scale t13_16 t62_64 t5_8 (tables1 i) j k r := by
  decide +kernel

theorem mediumTest_1 : Covers (Cube mediumTest) ⟨13,16⟩ ⟨62,64⟩ ⟨5,8⟩ :=
  two mediumTest_ok
    (terminal act13_16 act62_64 act5_8 signs_mediumTest_1_0)
    (terminal act13_16 act62_64 act5_8 signs_mediumTest_1_1)

private theorem signs_mediumTest_2_0 :
    ∀ i j k r, 0 < scale t13_16 t63_64 t10_16 (tables0 i) j k r := by
  decide +kernel

private theorem signs_mediumTest_2_1 :
    ∀ i j k r, 0 < scale t13_16 t63_64 t10_16 (tables1 i) j k r := by
  decide +kernel

theorem mediumTest_2 : Covers (Cube mediumTest) ⟨13,16⟩ ⟨63,64⟩ ⟨10,16⟩ :=
  two mediumTest_ok
    (terminal act13_16 act63_64 act10_16 signs_mediumTest_2_0)
    (terminal act13_16 act63_64 act10_16 signs_mediumTest_2_1)

private theorem signs_mediumTest_3_0 :
    ∀ i j k r, 0 < scale t13_16 t63_64 t11_16 (tables0 i) j k r := by
  decide +kernel

private theorem signs_mediumTest_3_1 :
    ∀ i j k r, 0 < scale t13_16 t63_64 t11_16 (tables1 i) j k r := by
  decide +kernel

theorem mediumTest_3 : Covers (Cube mediumTest) ⟨13,16⟩ ⟨63,64⟩ ⟨11,16⟩ :=
  two mediumTest_ok
    (terminal act13_16 act63_64 act11_16 signs_mediumTest_3_0)
    (terminal act13_16 act63_64 act11_16 signs_mediumTest_3_1)

private theorem signs_mediumTest_4_0 :
    ∀ i j k r, 0 < scale t14_16 t6_8 t10_16 (tables0 i) j k r := by
  decide +kernel

private theorem signs_mediumTest_4_1 :
    ∀ i j k r, 0 < scale t14_16 t6_8 t10_16 (tables1 i) j k r := by
  decide +kernel

theorem mediumTest_4 : Covers (Cube mediumTest) ⟨14,16⟩ ⟨6,8⟩ ⟨10,16⟩ :=
  two mediumTest_ok
    (terminal act14_16 act6_8 act10_16 signs_mediumTest_4_0)
    (terminal act14_16 act6_8 act10_16 signs_mediumTest_4_1)

end RA18.Fourth.Spin.Sharp.T8
