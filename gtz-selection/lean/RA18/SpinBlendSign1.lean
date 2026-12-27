module
public import RA18.SpinBlendMaps
public import RA18.SpinBlendT1
@[expose] public section
/-! Check every box using test 1. -/
noncomputable section
namespace RA18.Fourth.Spin.Blend.T1
open Box Map
set_option maxHeartbeats 20000000
set_option maxRecDepth 26000

private theorem signs_hiTest_0_0 :
    ∀ i j k r, 0 < scale t1_2 t0_1 t0_2 (tables0 i) j k r := by
  decide +kernel

theorem hiTest_0 : Covers (Cube hiTest) ⟨1,2⟩ ⟨0,1⟩ ⟨0,2⟩ :=
  one hiTest_ok
    (terminal act1_2 act0_1 act0_2 signs_hiTest_0_0)

private theorem signs_hiTest_1_0 :
    ∀ i j k r, 0 < scale t3_4 t0_2 t4_8 (tables0 i) j k r := by
  decide +kernel

theorem hiTest_1 : Covers (Cube hiTest) ⟨3,4⟩ ⟨0,2⟩ ⟨4,8⟩ :=
  one hiTest_ok
    (terminal act3_4 act0_2 act4_8 signs_hiTest_1_0)

private theorem signs_hiTest_2_0 :
    ∀ i j k r, 0 < scale t3_4 t0_2 t5_8 (tables0 i) j k r := by
  decide +kernel

theorem hiTest_2 : Covers (Cube hiTest) ⟨3,4⟩ ⟨0,2⟩ ⟨5,8⟩ :=
  one hiTest_ok
    (terminal act3_4 act0_2 act5_8 signs_hiTest_2_0)

private theorem signs_hiTest_3_0 :
    ∀ i j k r, 0 < scale t3_4 t2_4 t4_8 (tables0 i) j k r := by
  decide +kernel

theorem hiTest_3 : Covers (Cube hiTest) ⟨3,4⟩ ⟨2,4⟩ ⟨4,8⟩ :=
  one hiTest_ok
    (terminal act3_4 act2_4 act4_8 signs_hiTest_3_0)

private theorem signs_hiTest_4_0 :
    ∀ i j k r, 0 < scale t6_8 t3_4 t4_8 (tables0 i) j k r := by
  decide +kernel

theorem hiTest_4 : Covers (Cube hiTest) ⟨6,8⟩ ⟨3,4⟩ ⟨4,8⟩ :=
  one hiTest_ok
    (terminal act6_8 act3_4 act4_8 signs_hiTest_4_0)

private theorem signs_hiTest_5_0 :
    ∀ i j k r, 0 < scale t7_8 t6_8 t4_8 (tables0 i) j k r := by
  decide +kernel

theorem hiTest_5 : Covers (Cube hiTest) ⟨7,8⟩ ⟨6,8⟩ ⟨4,8⟩ :=
  one hiTest_ok
    (terminal act7_8 act6_8 act4_8 signs_hiTest_5_0)

private theorem signs_hiTest_6_0 :
    ∀ i j k r, 0 < scale t7_8 t14_16 t4_8 (tables0 i) j k r := by
  decide +kernel

theorem hiTest_6 : Covers (Cube hiTest) ⟨7,8⟩ ⟨14,16⟩ ⟨4,8⟩ :=
  one hiTest_ok
    (terminal act7_8 act14_16 act4_8 signs_hiTest_6_0)

private theorem signs_hiTest_7_0 :
    ∀ i j k r, 0 < scale t14_16 t15_16 t4_8 (tables0 i) j k r := by
  decide +kernel

theorem hiTest_7 : Covers (Cube hiTest) ⟨14,16⟩ ⟨15,16⟩ ⟨4,8⟩ :=
  one hiTest_ok
    (terminal act14_16 act15_16 act4_8 signs_hiTest_7_0)

private theorem signs_hiTest_8_0 :
    ∀ i j k r, 0 < scale t15_16 t15_16 t4_8 (tables0 i) j k r := by
  decide +kernel

theorem hiTest_8 : Covers (Cube hiTest) ⟨15,16⟩ ⟨15,16⟩ ⟨4,8⟩ :=
  one hiTest_ok
    (terminal act15_16 act15_16 act4_8 signs_hiTest_8_0)

private theorem signs_hiTest_9_0 :
    ∀ i j k r, 0 < scale t3_4 t2_4 t5_8 (tables0 i) j k r := by
  decide +kernel

theorem hiTest_9 : Covers (Cube hiTest) ⟨3,4⟩ ⟨2,4⟩ ⟨5,8⟩ :=
  one hiTest_ok
    (terminal act3_4 act2_4 act5_8 signs_hiTest_9_0)

private theorem signs_hiTest_10_0 :
    ∀ i j k r, 0 < scale t6_8 t6_8 t5_8 (tables0 i) j k r := by
  decide +kernel

theorem hiTest_10 : Covers (Cube hiTest) ⟨6,8⟩ ⟨6,8⟩ ⟨5,8⟩ :=
  one hiTest_ok
    (terminal act6_8 act6_8 act5_8 signs_hiTest_10_0)

private theorem signs_hiTest_11_0 :
    ∀ i j k r, 0 < scale t6_8 t14_16 t5_8 (tables0 i) j k r := by
  decide +kernel

theorem hiTest_11 : Covers (Cube hiTest) ⟨6,8⟩ ⟨14,16⟩ ⟨5,8⟩ :=
  one hiTest_ok
    (terminal act6_8 act14_16 act5_8 signs_hiTest_11_0)

private theorem signs_hiTest_12_0 :
    ∀ i j k r, 0 < scale t6_8 t30_32 t5_8 (tables0 i) j k r := by
  decide +kernel

theorem hiTest_12 : Covers (Cube hiTest) ⟨6,8⟩ ⟨30,32⟩ ⟨5,8⟩ :=
  one hiTest_ok
    (terminal act6_8 act30_32 act5_8 signs_hiTest_12_0)

private theorem signs_hiTest_13_0 :
    ∀ i j k r, 0 < scale t6_8 t31_32 t5_8 (tables0 i) j k r := by
  decide +kernel

theorem hiTest_13 : Covers (Cube hiTest) ⟨6,8⟩ ⟨31,32⟩ ⟨5,8⟩ :=
  one hiTest_ok
    (terminal act6_8 act31_32 act5_8 signs_hiTest_13_0)

private theorem signs_hiTest_14_0 :
    ∀ i j k r, 0 < scale t7_8 t6_8 t5_8 (tables0 i) j k r := by
  decide +kernel

theorem hiTest_14 : Covers (Cube hiTest) ⟨7,8⟩ ⟨6,8⟩ ⟨5,8⟩ :=
  one hiTest_ok
    (terminal act7_8 act6_8 act5_8 signs_hiTest_14_0)

private theorem signs_hiTest_15_0 :
    ∀ i j k r, 0 < scale t7_8 t14_16 t5_8 (tables0 i) j k r := by
  decide +kernel

theorem hiTest_15 : Covers (Cube hiTest) ⟨7,8⟩ ⟨14,16⟩ ⟨5,8⟩ :=
  one hiTest_ok
    (terminal act7_8 act14_16 act5_8 signs_hiTest_15_0)

private theorem signs_hiTest_16_0 :
    ∀ i j k r, 0 < scale t14_16 t30_32 t5_8 (tables0 i) j k r := by
  decide +kernel

theorem hiTest_16 : Covers (Cube hiTest) ⟨14,16⟩ ⟨30,32⟩ ⟨5,8⟩ :=
  one hiTest_ok
    (terminal act14_16 act30_32 act5_8 signs_hiTest_16_0)

private theorem signs_hiTest_17_0 :
    ∀ i j k r, 0 < scale t14_16 t31_32 t5_8 (tables0 i) j k r := by
  decide +kernel

theorem hiTest_17 : Covers (Cube hiTest) ⟨14,16⟩ ⟨31,32⟩ ⟨5,8⟩ :=
  one hiTest_ok
    (terminal act14_16 act31_32 act5_8 signs_hiTest_17_0)

private theorem signs_hiTest_18_0 :
    ∀ i j k r, 0 < scale t15_16 t15_16 t5_8 (tables0 i) j k r := by
  decide +kernel

theorem hiTest_18 : Covers (Cube hiTest) ⟨15,16⟩ ⟨15,16⟩ ⟨5,8⟩ :=
  one hiTest_ok
    (terminal act15_16 act15_16 act5_8 signs_hiTest_18_0)

private theorem signs_hiTest_19_0 :
    ∀ i j k r, 0 < scale t7_8 t0_1 t3_4 (tables0 i) j k r := by
  decide +kernel

theorem hiTest_19 : Covers (Cube hiTest) ⟨7,8⟩ ⟨0,1⟩ ⟨3,4⟩ :=
  one hiTest_ok
    (terminal act7_8 act0_1 act3_4 signs_hiTest_19_0)

end RA18.Fourth.Spin.Blend.T1
