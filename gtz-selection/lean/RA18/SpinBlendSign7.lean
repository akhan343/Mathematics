module
public import RA18.SpinBlendMaps
public import RA18.SpinBlendT7
@[expose] public section
/-! Check every box using test 7. -/
noncomputable section
namespace RA18.Fourth.Spin.Blend.T7
open Box Map
set_option maxHeartbeats 20000000
set_option maxRecDepth 26000

private theorem signs_loTest_0_0 :
    ∀ i j k r, 0 < scale t14_16 t0_1 t1_4 (tables0 i) j k r := by
  decide +kernel

private theorem signs_loTest_0_1 :
    ∀ i j k r, 0 < scale t14_16 t0_1 t1_4 (tables1 i) j k r := by
  decide +kernel

theorem loTest_0 : Covers (Cube loTest) ⟨14,16⟩ ⟨0,1⟩ ⟨1,4⟩ :=
  two loTest_ok
    (terminal act14_16 act0_1 act1_4 signs_loTest_0_0)
    (terminal act14_16 act0_1 act1_4 signs_loTest_0_1)

private theorem signs_loTest_1_0 :
    ∀ i j k r, 0 < scale t58_64 t7_8 t8_16 (tables0 i) j k r := by
  decide +kernel

private theorem signs_loTest_1_1 :
    ∀ i j k r, 0 < scale t58_64 t7_8 t8_16 (tables1 i) j k r := by
  decide +kernel

theorem loTest_1 : Covers (Cube loTest) ⟨58,64⟩ ⟨7,8⟩ ⟨8,16⟩ :=
  two loTest_ok
    (terminal act58_64 act7_8 act8_16 signs_loTest_1_0)
    (terminal act58_64 act7_8 act8_16 signs_loTest_1_1)

private theorem signs_loTest_2_0 :
    ∀ i j k r, 0 < scale t58_64 t30_32 t9_16 (tables0 i) j k r := by
  decide +kernel

private theorem signs_loTest_2_1 :
    ∀ i j k r, 0 < scale t58_64 t30_32 t9_16 (tables1 i) j k r := by
  decide +kernel

theorem loTest_2 : Covers (Cube loTest) ⟨58,64⟩ ⟨30,32⟩ ⟨9,16⟩ :=
  two loTest_ok
    (terminal act58_64 act30_32 act9_16 signs_loTest_2_0)
    (terminal act58_64 act30_32 act9_16 signs_loTest_2_1)

private theorem signs_loTest_3_0 :
    ∀ i j k r, 0 < scale t233_256 t31_32 t9_16 (tables0 i) j k r := by
  decide +kernel

private theorem signs_loTest_3_1 :
    ∀ i j k r, 0 < scale t233_256 t31_32 t9_16 (tables1 i) j k r := by
  decide +kernel

theorem loTest_3 : Covers (Cube loTest) ⟨233,256⟩ ⟨31,32⟩ ⟨9,16⟩ :=
  two loTest_ok
    (terminal act233_256 act31_32 act9_16 signs_loTest_3_0)
    (terminal act233_256 act31_32 act9_16 signs_loTest_3_1)

private theorem signs_loTest_4_0 :
    ∀ i j k r, 0 < scale t117_128 t31_32 t9_16 (tables0 i) j k r := by
  decide +kernel

private theorem signs_loTest_4_1 :
    ∀ i j k r, 0 < scale t117_128 t31_32 t9_16 (tables1 i) j k r := by
  decide +kernel

theorem loTest_4 : Covers (Cube loTest) ⟨117,128⟩ ⟨31,32⟩ ⟨9,16⟩ :=
  two loTest_ok
    (terminal act117_128 act31_32 act9_16 signs_loTest_4_0)
    (terminal act117_128 act31_32 act9_16 signs_loTest_4_1)

private theorem signs_loTest_5_0 :
    ∀ i j k r, 0 < scale t117_128 t31_32 t5_8 (tables0 i) j k r := by
  decide +kernel

private theorem signs_loTest_5_1 :
    ∀ i j k r, 0 < scale t117_128 t31_32 t5_8 (tables1 i) j k r := by
  decide +kernel

theorem loTest_5 : Covers (Cube loTest) ⟨117,128⟩ ⟨31,32⟩ ⟨5,8⟩ :=
  two loTest_ok
    (terminal act117_128 act31_32 act5_8 signs_loTest_5_0)
    (terminal act117_128 act31_32 act5_8 signs_loTest_5_1)

private theorem signs_loTest_6_0 :
    ∀ i j k r, 0 < scale t236_256 t7_8 t5_8 (tables0 i) j k r := by
  decide +kernel

private theorem signs_loTest_6_1 :
    ∀ i j k r, 0 < scale t236_256 t7_8 t5_8 (tables1 i) j k r := by
  decide +kernel

theorem loTest_6 : Covers (Cube loTest) ⟨236,256⟩ ⟨7,8⟩ ⟨5,8⟩ :=
  two loTest_ok
    (terminal act236_256 act7_8 act5_8 signs_loTest_6_0)
    (terminal act236_256 act7_8 act5_8 signs_loTest_6_1)

end RA18.Fourth.Spin.Blend.T7
