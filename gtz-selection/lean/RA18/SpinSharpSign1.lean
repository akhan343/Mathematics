module
public import RA18.SpinSharpMaps
public import RA18.SpinSharpT1
@[expose] public section
/-! Check every box using test 1. -/
noncomputable section
namespace RA18.Fourth.Spin.Sharp.T1
open Box Map Blend
set_option maxHeartbeats 20000000
set_option maxRecDepth 26000

private theorem signs_highTest_0_0 :
    ∀ i j k r, 0 < scale t1_2 t0_1 t0_2 (tables0 i) j k r := by
  decide +kernel

theorem highTest_0 : Covers (Cube highTest) ⟨1,2⟩ ⟨0,1⟩ ⟨0,2⟩ :=
  one highTest_ok
    (terminal act1_2 act0_1 act0_2 signs_highTest_0_0)

private theorem signs_highTest_1_0 :
    ∀ i j k r, 0 < scale t3_4 t0_1 t8_16 (tables0 i) j k r := by
  decide +kernel

theorem highTest_1 : Covers (Cube highTest) ⟨3,4⟩ ⟨0,1⟩ ⟨8,16⟩ :=
  one highTest_ok
    (terminal act3_4 act0_1 act8_16 signs_highTest_1_0)

private theorem signs_highTest_2_0 :
    ∀ i j k r, 0 < scale t6_8 t0_1 t9_16 (tables0 i) j k r := by
  decide +kernel

theorem highTest_2 : Covers (Cube highTest) ⟨6,8⟩ ⟨0,1⟩ ⟨9,16⟩ :=
  one highTest_ok
    (terminal act6_8 act0_1 act9_16 signs_highTest_2_0)

private theorem signs_highTest_3_0 :
    ∀ i j k r, 0 < scale t7_8 t0_2 t9_16 (tables0 i) j k r := by
  decide +kernel

theorem highTest_3 : Covers (Cube highTest) ⟨7,8⟩ ⟨0,2⟩ ⟨9,16⟩ :=
  one highTest_ok
    (terminal act7_8 act0_2 act9_16 signs_highTest_3_0)

private theorem signs_highTest_4_0 :
    ∀ i j k r, 0 < scale t7_8 t2_4 t9_16 (tables0 i) j k r := by
  decide +kernel

theorem highTest_4 : Covers (Cube highTest) ⟨7,8⟩ ⟨2,4⟩ ⟨9,16⟩ :=
  one highTest_ok
    (terminal act7_8 act2_4 act9_16 signs_highTest_4_0)

private theorem signs_highTest_5_0 :
    ∀ i j k r, 0 < scale t7_8 t6_8 t9_16 (tables0 i) j k r := by
  decide +kernel

theorem highTest_5 : Covers (Cube highTest) ⟨7,8⟩ ⟨6,8⟩ ⟨9,16⟩ :=
  one highTest_ok
    (terminal act7_8 act6_8 act9_16 signs_highTest_5_0)

private theorem signs_highTest_6_0 :
    ∀ i j k r, 0 < scale t14_16 t7_8 t9_16 (tables0 i) j k r := by
  decide +kernel

theorem highTest_6 : Covers (Cube highTest) ⟨14,16⟩ ⟨7,8⟩ ⟨9,16⟩ :=
  one highTest_ok
    (terminal act14_16 act7_8 act9_16 signs_highTest_6_0)

private theorem signs_highTest_7_0 :
    ∀ i j k r, 0 < scale t15_16 t7_8 t9_16 (tables0 i) j k r := by
  decide +kernel

theorem highTest_7 : Covers (Cube highTest) ⟨15,16⟩ ⟨7,8⟩ ⟨9,16⟩ :=
  one highTest_ok
    (terminal act15_16 act7_8 act9_16 signs_highTest_7_0)

private theorem signs_highTest_8_0 :
    ∀ i j k r, 0 < scale t3_4 t0_2 t5_8 (tables0 i) j k r := by
  decide +kernel

theorem highTest_8 : Covers (Cube highTest) ⟨3,4⟩ ⟨0,2⟩ ⟨5,8⟩ :=
  one highTest_ok
    (terminal act3_4 act0_2 act5_8 signs_highTest_8_0)

private theorem signs_highTest_9_0 :
    ∀ i j k r, 0 < scale t6_8 t14_16 t10_16 (tables0 i) j k r := by
  decide +kernel

theorem highTest_9 : Covers (Cube highTest) ⟨6,8⟩ ⟨14,16⟩ ⟨10,16⟩ :=
  one highTest_ok
    (terminal act6_8 act14_16 act10_16 signs_highTest_9_0)

private theorem signs_highTest_10_0 :
    ∀ i j k r, 0 < scale t6_8 t15_16 t10_16 (tables0 i) j k r := by
  decide +kernel

theorem highTest_10 : Covers (Cube highTest) ⟨6,8⟩ ⟨15,16⟩ ⟨10,16⟩ :=
  one highTest_ok
    (terminal act6_8 act15_16 act10_16 signs_highTest_10_0)

private theorem signs_highTest_11_0 :
    ∀ i j k r, 0 < scale t13_16 t15_16 t11_16 (tables0 i) j k r := by
  decide +kernel

theorem highTest_11 : Covers (Cube highTest) ⟨13,16⟩ ⟨15,16⟩ ⟨11,16⟩ :=
  one highTest_ok
    (terminal act13_16 act15_16 act11_16 signs_highTest_11_0)

private theorem signs_highTest_12_0 :
    ∀ i j k r, 0 < scale t7_8 t2_4 t5_8 (tables0 i) j k r := by
  decide +kernel

theorem highTest_12 : Covers (Cube highTest) ⟨7,8⟩ ⟨2,4⟩ ⟨5,8⟩ :=
  one highTest_ok
    (terminal act7_8 act2_4 act5_8 signs_highTest_12_0)

private theorem signs_highTest_13_0 :
    ∀ i j k r, 0 < scale t7_8 t6_8 t5_8 (tables0 i) j k r := by
  decide +kernel

theorem highTest_13 : Covers (Cube highTest) ⟨7,8⟩ ⟨6,8⟩ ⟨5,8⟩ :=
  one highTest_ok
    (terminal act7_8 act6_8 act5_8 signs_highTest_13_0)

private theorem signs_highTest_14_0 :
    ∀ i j k r, 0 < scale t7_8 t14_16 t5_8 (tables0 i) j k r := by
  decide +kernel

theorem highTest_14 : Covers (Cube highTest) ⟨7,8⟩ ⟨14,16⟩ ⟨5,8⟩ :=
  one highTest_ok
    (terminal act7_8 act14_16 act5_8 signs_highTest_14_0)

private theorem signs_highTest_15_0 :
    ∀ i j k r, 0 < scale t7_8 t15_16 t5_8 (tables0 i) j k r := by
  decide +kernel

theorem highTest_15 : Covers (Cube highTest) ⟨7,8⟩ ⟨15,16⟩ ⟨5,8⟩ :=
  one highTest_ok
    (terminal act7_8 act15_16 act5_8 signs_highTest_15_0)

private theorem signs_highTest_16_0 :
    ∀ i j k r, 0 < scale t7_8 t0_1 t3_4 (tables0 i) j k r := by
  decide +kernel

theorem highTest_16 : Covers (Cube highTest) ⟨7,8⟩ ⟨0,1⟩ ⟨3,4⟩ :=
  one highTest_ok
    (terminal act7_8 act0_1 act3_4 signs_highTest_16_0)

end RA18.Fourth.Spin.Sharp.T1
