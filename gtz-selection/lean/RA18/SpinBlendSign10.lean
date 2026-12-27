module
public import RA18.SpinBlendMaps
public import RA18.SpinBlendT10
@[expose] public section
/-! Check every box using test 10. -/
noncomputable section
namespace RA18.Fourth.Spin.Blend.T10
open Box Map
set_option maxHeartbeats 20000000
set_option maxRecDepth 26000

private theorem signs_loTest_0_0 :
    ∀ i j k r, 0 < scale t1_2 t0_1 t0_4 (tables0 i) j k r := by
  decide +kernel

private theorem signs_loTest_0_1 :
    ∀ i j k r, 0 < scale t1_2 t0_1 t0_4 (tables1 i) j k r := by
  decide +kernel

theorem loTest_0 : Covers (Cube loTest) ⟨1,2⟩ ⟨0,1⟩ ⟨0,4⟩ :=
  two loTest_ok
    (terminal act1_2 act0_1 act0_4 signs_loTest_0_0)
    (terminal act1_2 act0_1 act0_4 signs_loTest_0_1)

private theorem signs_loTest_1_0 :
    ∀ i j k r, 0 < scale t15_16 t0_1 t2_8 (tables0 i) j k r := by
  decide +kernel

private theorem signs_loTest_1_1 :
    ∀ i j k r, 0 < scale t15_16 t0_1 t2_8 (tables1 i) j k r := by
  decide +kernel

theorem loTest_1 : Covers (Cube loTest) ⟨15,16⟩ ⟨0,1⟩ ⟨2,8⟩ :=
  two loTest_ok
    (terminal act15_16 act0_1 act2_8 signs_loTest_1_0)
    (terminal act15_16 act0_1 act2_8 signs_loTest_1_1)

private theorem signs_loTest_2_0 :
    ∀ i j k r, 0 < scale t15_16 t0_1 t3_8 (tables0 i) j k r := by
  decide +kernel

private theorem signs_loTest_2_1 :
    ∀ i j k r, 0 < scale t15_16 t0_1 t3_8 (tables1 i) j k r := by
  decide +kernel

theorem loTest_2 : Covers (Cube loTest) ⟨15,16⟩ ⟨0,1⟩ ⟨3,8⟩ :=
  two loTest_ok
    (terminal act15_16 act0_1 act3_8 signs_loTest_2_0)
    (terminal act15_16 act0_1 act3_8 signs_loTest_2_1)

private theorem signs_loTest_3_0 :
    ∀ i j k r, 0 < scale t1_2 t0_2 t2_4 (tables0 i) j k r := by
  decide +kernel

private theorem signs_loTest_3_1 :
    ∀ i j k r, 0 < scale t1_2 t0_2 t2_4 (tables1 i) j k r := by
  decide +kernel

theorem loTest_3 : Covers (Cube loTest) ⟨1,2⟩ ⟨0,2⟩ ⟨2,4⟩ :=
  two loTest_ok
    (terminal act1_2 act0_2 act2_4 signs_loTest_3_0)
    (terminal act1_2 act0_2 act2_4 signs_loTest_3_1)

private theorem signs_loTest_4_0 :
    ∀ i j k r, 0 < scale t31_32 t1_2 t2_4 (tables0 i) j k r := by
  decide +kernel

private theorem signs_loTest_4_1 :
    ∀ i j k r, 0 < scale t31_32 t1_2 t2_4 (tables1 i) j k r := by
  decide +kernel

theorem loTest_4 : Covers (Cube loTest) ⟨31,32⟩ ⟨1,2⟩ ⟨2,4⟩ :=
  two loTest_ok
    (terminal act31_32 act1_2 act2_4 signs_loTest_4_0)
    (terminal act31_32 act1_2 act2_4 signs_loTest_4_1)

end RA18.Fourth.Spin.Blend.T10
