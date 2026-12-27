module
public import RA18.SpinBlendMaps
public import RA18.SpinBlendT0
@[expose] public section
/-! Check every box using test 0. -/
noncomputable section
namespace RA18.Fourth.Spin.Blend.T0
open Box Map
set_option maxHeartbeats 20000000
set_option maxRecDepth 26000

private theorem signs_hiTest_0_0 :
    ∀ i j k r, 0 < scale t0_2 t0_1 t0_2 (tables0 i) j k r := by
  decide +kernel

theorem hiTest_0 : Covers (Cube hiTest) ⟨0,2⟩ ⟨0,1⟩ ⟨0,2⟩ :=
  one hiTest_ok
    (terminal act0_2 act0_1 act0_2 signs_hiTest_0_0)

private theorem signs_hiTest_1_0 :
    ∀ i j k r, 0 < scale t0_2 t0_1 t1_2 (tables0 i) j k r := by
  decide +kernel

theorem hiTest_1 : Covers (Cube hiTest) ⟨0,2⟩ ⟨0,1⟩ ⟨1,2⟩ :=
  one hiTest_ok
    (terminal act0_2 act0_1 act1_2 signs_hiTest_1_0)

private theorem signs_hiTest_2_0 :
    ∀ i j k r, 0 < scale t2_4 t0_2 t2_4 (tables0 i) j k r := by
  decide +kernel

theorem hiTest_2 : Covers (Cube hiTest) ⟨2,4⟩ ⟨0,2⟩ ⟨2,4⟩ :=
  one hiTest_ok
    (terminal act2_4 act0_2 act2_4 signs_hiTest_2_0)

private theorem signs_hiTest_3_0 :
    ∀ i j k r, 0 < scale t2_4 t1_2 t2_4 (tables0 i) j k r := by
  decide +kernel

theorem hiTest_3 : Covers (Cube hiTest) ⟨2,4⟩ ⟨1,2⟩ ⟨2,4⟩ :=
  one hiTest_ok
    (terminal act2_4 act1_2 act2_4 signs_hiTest_3_0)

private theorem signs_hiTest_4_0 :
    ∀ i j k r, 0 < scale t2_4 t0_1 t3_4 (tables0 i) j k r := by
  decide +kernel

theorem hiTest_4 : Covers (Cube hiTest) ⟨2,4⟩ ⟨0,1⟩ ⟨3,4⟩ :=
  one hiTest_ok
    (terminal act2_4 act0_1 act3_4 signs_hiTest_4_0)

private theorem signs_hiTest_5_0 :
    ∀ i j k r, 0 < scale t6_8 t0_1 t3_4 (tables0 i) j k r := by
  decide +kernel

theorem hiTest_5 : Covers (Cube hiTest) ⟨6,8⟩ ⟨0,1⟩ ⟨3,4⟩ :=
  one hiTest_ok
    (terminal act6_8 act0_1 act3_4 signs_hiTest_5_0)

private theorem signs_loTest_0_0 :
    ∀ i j k r, 0 < scale t2_4 t0_1 t1_4 (tables0 i) j k r := by
  decide +kernel

theorem loTest_0 : Covers (Cube loTest) ⟨2,4⟩ ⟨0,1⟩ ⟨1,4⟩ :=
  one loTest_ok
    (terminal act2_4 act0_1 act1_4 signs_loTest_0_0)

private theorem signs_loTest_1_0 :
    ∀ i j k r, 0 < scale t2_4 t1_2 t2_4 (tables0 i) j k r := by
  decide +kernel

theorem loTest_1 : Covers (Cube loTest) ⟨2,4⟩ ⟨1,2⟩ ⟨2,4⟩ :=
  one loTest_ok
    (terminal act2_4 act1_2 act2_4 signs_loTest_1_0)

private theorem signs_loTest_2_0 :
    ∀ i j k r, 0 < scale t6_8 t2_4 t4_8 (tables0 i) j k r := by
  decide +kernel

theorem loTest_2 : Covers (Cube loTest) ⟨6,8⟩ ⟨2,4⟩ ⟨4,8⟩ :=
  one loTest_ok
    (terminal act6_8 act2_4 act4_8 signs_loTest_2_0)

private theorem signs_loTest_3_0 :
    ∀ i j k r, 0 < scale t6_8 t2_4 t5_8 (tables0 i) j k r := by
  decide +kernel

theorem loTest_3 : Covers (Cube loTest) ⟨6,8⟩ ⟨2,4⟩ ⟨5,8⟩ :=
  one loTest_ok
    (terminal act6_8 act2_4 act5_8 signs_loTest_3_0)

private theorem signs_loTest_4_0 :
    ∀ i j k r, 0 < scale t56_64 t2_4 t4_8 (tables0 i) j k r := by
  decide +kernel

theorem loTest_4 : Covers (Cube loTest) ⟨56,64⟩ ⟨2,4⟩ ⟨4,8⟩ :=
  one loTest_ok
    (terminal act56_64 act2_4 act4_8 signs_loTest_4_0)

private theorem signs_loTest_5_0 :
    ∀ i j k r, 0 < scale t2_4 t1_2 t3_4 (tables0 i) j k r := by
  decide +kernel

theorem loTest_5 : Covers (Cube loTest) ⟨2,4⟩ ⟨1,2⟩ ⟨3,4⟩ :=
  one loTest_ok
    (terminal act2_4 act1_2 act3_4 signs_loTest_5_0)

end RA18.Fourth.Spin.Blend.T0
