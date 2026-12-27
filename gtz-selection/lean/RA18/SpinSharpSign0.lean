module
public import RA18.SpinSharpMaps
public import RA18.SpinSharpT0
@[expose] public section
/-! Check every box using test 0. -/
noncomputable section
namespace RA18.Fourth.Spin.Sharp.T0
open Box Map Blend
set_option maxHeartbeats 20000000
set_option maxRecDepth 26000

private theorem signs_highTest_0_0 :
    ∀ i j k r, 0 < scale t0_2 t0_1 t0_2 (tables0 i) j k r := by
  decide +kernel

theorem highTest_0 : Covers (Cube highTest) ⟨0,2⟩ ⟨0,1⟩ ⟨0,2⟩ :=
  one highTest_ok
    (terminal act0_2 act0_1 act0_2 signs_highTest_0_0)

private theorem signs_highTest_1_0 :
    ∀ i j k r, 0 < scale t0_2 t0_1 t1_2 (tables0 i) j k r := by
  decide +kernel

theorem highTest_1 : Covers (Cube highTest) ⟨0,2⟩ ⟨0,1⟩ ⟨1,2⟩ :=
  one highTest_ok
    (terminal act0_2 act0_1 act1_2 signs_highTest_1_0)

private theorem signs_highTest_2_0 :
    ∀ i j k r, 0 < scale t2_4 t0_1 t2_4 (tables0 i) j k r := by
  decide +kernel

theorem highTest_2 : Covers (Cube highTest) ⟨2,4⟩ ⟨0,1⟩ ⟨2,4⟩ :=
  one highTest_ok
    (terminal act2_4 act0_1 act2_4 signs_highTest_2_0)

private theorem signs_highTest_3_0 :
    ∀ i j k r, 0 < scale t2_4 t0_1 t3_4 (tables0 i) j k r := by
  decide +kernel

theorem highTest_3 : Covers (Cube highTest) ⟨2,4⟩ ⟨0,1⟩ ⟨3,4⟩ :=
  one highTest_ok
    (terminal act2_4 act0_1 act3_4 signs_highTest_3_0)

private theorem signs_highTest_4_0 :
    ∀ i j k r, 0 < scale t6_8 t2_4 t5_8 (tables0 i) j k r := by
  decide +kernel

theorem highTest_4 : Covers (Cube highTest) ⟨6,8⟩ ⟨2,4⟩ ⟨5,8⟩ :=
  one highTest_ok
    (terminal act6_8 act2_4 act5_8 signs_highTest_4_0)

private theorem signs_highTest_5_0 :
    ∀ i j k r, 0 < scale t6_8 t6_8 t10_16 (tables0 i) j k r := by
  decide +kernel

theorem highTest_5 : Covers (Cube highTest) ⟨6,8⟩ ⟨6,8⟩ ⟨10,16⟩ :=
  one highTest_ok
    (terminal act6_8 act6_8 act10_16 signs_highTest_5_0)

private theorem signs_highTest_6_0 :
    ∀ i j k r, 0 < scale t6_8 t6_8 t11_16 (tables0 i) j k r := by
  decide +kernel

theorem highTest_6 : Covers (Cube highTest) ⟨6,8⟩ ⟨6,8⟩ ⟨11,16⟩ :=
  one highTest_ok
    (terminal act6_8 act6_8 act11_16 signs_highTest_6_0)

private theorem signs_highTest_7_0 :
    ∀ i j k r, 0 < scale t12_16 t7_8 t11_16 (tables0 i) j k r := by
  decide +kernel

theorem highTest_7 : Covers (Cube highTest) ⟨12,16⟩ ⟨7,8⟩ ⟨11,16⟩ :=
  one highTest_ok
    (terminal act12_16 act7_8 act11_16 signs_highTest_7_0)

private theorem signs_highTest_8_0 :
    ∀ i j k r, 0 < scale t13_16 t14_16 t11_16 (tables0 i) j k r := by
  decide +kernel

theorem highTest_8 : Covers (Cube highTest) ⟨13,16⟩ ⟨14,16⟩ ⟨11,16⟩ :=
  one highTest_ok
    (terminal act13_16 act14_16 act11_16 signs_highTest_8_0)

private theorem signs_highTest_9_0 :
    ∀ i j k r, 0 < scale t6_8 t0_1 t3_4 (tables0 i) j k r := by
  decide +kernel

theorem highTest_9 : Covers (Cube highTest) ⟨6,8⟩ ⟨0,1⟩ ⟨3,4⟩ :=
  one highTest_ok
    (terminal act6_8 act0_1 act3_4 signs_highTest_9_0)

private theorem signs_mediumTest_0_0 :
    ∀ i j k r, 0 < scale t0_2 t1_2 t1_2 (tables0 i) j k r := by
  decide +kernel

theorem mediumTest_0 : Covers (Cube mediumTest) ⟨0,2⟩ ⟨1,2⟩ ⟨1,2⟩ :=
  one mediumTest_ok
    (terminal act0_2 act1_2 act1_2 signs_mediumTest_0_0)

private theorem signs_mediumTest_1_0 :
    ∀ i j k r, 0 < scale t2_4 t2_4 t1_2 (tables0 i) j k r := by
  decide +kernel

theorem mediumTest_1 : Covers (Cube mediumTest) ⟨2,4⟩ ⟨2,4⟩ ⟨1,2⟩ :=
  one mediumTest_ok
    (terminal act2_4 act2_4 act1_2 signs_mediumTest_1_0)

private theorem signs_mediumTest_2_0 :
    ∀ i j k r, 0 < scale t2_4 t3_4 t2_4 (tables0 i) j k r := by
  decide +kernel

theorem mediumTest_2 : Covers (Cube mediumTest) ⟨2,4⟩ ⟨3,4⟩ ⟨2,4⟩ :=
  one mediumTest_ok
    (terminal act2_4 act3_4 act2_4 signs_mediumTest_2_0)

private theorem signs_mediumTest_3_0 :
    ∀ i j k r, 0 < scale t6_8 t6_8 t5_8 (tables0 i) j k r := by
  decide +kernel

theorem mediumTest_3 : Covers (Cube mediumTest) ⟨6,8⟩ ⟨6,8⟩ ⟨5,8⟩ :=
  one mediumTest_ok
    (terminal act6_8 act6_8 act5_8 signs_mediumTest_3_0)

private theorem signs_mediumTest_4_0 :
    ∀ i j k r, 0 < scale t12_16 t15_16 t5_8 (tables0 i) j k r := by
  decide +kernel

theorem mediumTest_4 : Covers (Cube mediumTest) ⟨12,16⟩ ⟨15,16⟩ ⟨5,8⟩ :=
  one mediumTest_ok
    (terminal act12_16 act15_16 act5_8 signs_mediumTest_4_0)

private theorem signs_mediumTest_5_0 :
    ∀ i j k r, 0 < scale t14_16 t3_4 t23_32 (tables0 i) j k r := by
  decide +kernel

theorem mediumTest_5 : Covers (Cube mediumTest) ⟨14,16⟩ ⟨3,4⟩ ⟨23,32⟩ :=
  one mediumTest_ok
    (terminal act14_16 act3_4 act23_32 signs_mediumTest_5_0)

private theorem signs_mediumTest_6_0 :
    ∀ i j k r, 0 < scale t2_4 t3_4 t3_4 (tables0 i) j k r := by
  decide +kernel

theorem mediumTest_6 : Covers (Cube mediumTest) ⟨2,4⟩ ⟨3,4⟩ ⟨3,4⟩ :=
  one mediumTest_ok
    (terminal act2_4 act3_4 act3_4 signs_mediumTest_6_0)

private theorem signs_mediumTest_7_0 :
    ∀ i j k r, 0 < scale t3_4 t3_4 t3_4 (tables0 i) j k r := by
  decide +kernel

theorem mediumTest_7 : Covers (Cube mediumTest) ⟨3,4⟩ ⟨3,4⟩ ⟨3,4⟩ :=
  one mediumTest_ok
    (terminal act3_4 act3_4 act3_4 signs_mediumTest_7_0)

end RA18.Fourth.Spin.Sharp.T0
