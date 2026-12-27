module
public import RA18.SpinBlendMaps
public import RA18.SpinBlendT8
@[expose] public section
/-! Check every box using test 8. -/
noncomputable section
namespace RA18.Fourth.Spin.Blend.T8
open Box Map
set_option maxHeartbeats 20000000
set_option maxRecDepth 26000

private theorem signs_loTest_0_0 :
    ∀ i j k r, 0 < scale t59_64 t1_2 t4_8 (tables0 i) j k r := by
  decide +kernel

private theorem signs_loTest_0_1 :
    ∀ i j k r, 0 < scale t59_64 t1_2 t4_8 (tables1 i) j k r := by
  decide +kernel

theorem loTest_0 : Covers (Cube loTest) ⟨59,64⟩ ⟨1,2⟩ ⟨4,8⟩ :=
  two loTest_ok
    (terminal act59_64 act1_2 act4_8 signs_loTest_0_0)
    (terminal act59_64 act1_2 act4_8 signs_loTest_0_1)

private theorem signs_loTest_1_0 :
    ∀ i j k r, 0 < scale t237_256 t7_8 t5_8 (tables0 i) j k r := by
  decide +kernel

private theorem signs_loTest_1_1 :
    ∀ i j k r, 0 < scale t237_256 t7_8 t5_8 (tables1 i) j k r := by
  decide +kernel

theorem loTest_1 : Covers (Cube loTest) ⟨237,256⟩ ⟨7,8⟩ ⟨5,8⟩ :=
  two loTest_ok
    (terminal act237_256 act7_8 act5_8 signs_loTest_1_0)
    (terminal act237_256 act7_8 act5_8 signs_loTest_1_1)

private theorem signs_loTest_2_0 :
    ∀ i j k r, 0 < scale t119_128 t7_8 t5_8 (tables0 i) j k r := by
  decide +kernel

private theorem signs_loTest_2_1 :
    ∀ i j k r, 0 < scale t119_128 t7_8 t5_8 (tables1 i) j k r := by
  decide +kernel

theorem loTest_2 : Covers (Cube loTest) ⟨119,128⟩ ⟨7,8⟩ ⟨5,8⟩ :=
  two loTest_ok
    (terminal act119_128 act7_8 act5_8 signs_loTest_2_0)
    (terminal act119_128 act7_8 act5_8 signs_loTest_2_1)

private theorem signs_loTest_3_0 :
    ∀ i j k r, 0 < scale t120_128 t1_2 t4_8 (tables0 i) j k r := by
  decide +kernel

private theorem signs_loTest_3_1 :
    ∀ i j k r, 0 < scale t120_128 t1_2 t4_8 (tables1 i) j k r := by
  decide +kernel

theorem loTest_3 : Covers (Cube loTest) ⟨120,128⟩ ⟨1,2⟩ ⟨4,8⟩ :=
  two loTest_ok
    (terminal act120_128 act1_2 act4_8 signs_loTest_3_0)
    (terminal act120_128 act1_2 act4_8 signs_loTest_3_1)

private theorem signs_loTest_4_0 :
    ∀ i j k r, 0 < scale t30_32 t1_2 t5_8 (tables0 i) j k r := by
  decide +kernel

private theorem signs_loTest_4_1 :
    ∀ i j k r, 0 < scale t30_32 t1_2 t5_8 (tables1 i) j k r := by
  decide +kernel

theorem loTest_4 : Covers (Cube loTest) ⟨30,32⟩ ⟨1,2⟩ ⟨5,8⟩ :=
  two loTest_ok
    (terminal act30_32 act1_2 act5_8 signs_loTest_4_0)
    (terminal act30_32 act1_2 act5_8 signs_loTest_4_1)

end RA18.Fourth.Spin.Blend.T8
