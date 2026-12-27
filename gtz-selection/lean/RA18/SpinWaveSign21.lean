module
public import RA18.SpinWaveMaps
public import RA18.SpinWaveT21
@[expose] public section
/-! Check every box using test 21. -/
noncomputable section
namespace RA18.Fourth.Spin.Wave.T21
open Box Map Blend
set_option maxHeartbeats 20000000
set_option maxRecDepth 26000

private theorem signs_band5_0_0 :
    ∀ i j k r, 0 < scale t0_2 t0_2 t1_2 (tables0 i) j k r := by
  decide +kernel

theorem band5_0 : Covers band5 ⟨0,2⟩ ⟨0,2⟩ ⟨1,2⟩ :=
  one band5_ok
    (terminal act0_2 act0_2 act1_2 signs_band5_0_0)

private theorem signs_band5_1_0 :
    ∀ i j k r, 0 < scale t0_2 t1_2 t1_2 (tables0 i) j k r := by
  decide +kernel

theorem band5_1 : Covers band5 ⟨0,2⟩ ⟨1,2⟩ ⟨1,2⟩ :=
  one band5_ok
    (terminal act0_2 act1_2 act1_2 signs_band5_1_0)

private theorem signs_band5_2_0 :
    ∀ i j k r, 0 < scale t2_4 t1_2 t2_4 (tables0 i) j k r := by
  decide +kernel

theorem band5_2 : Covers band5 ⟨2,4⟩ ⟨1,2⟩ ⟨2,4⟩ :=
  one band5_ok
    (terminal act2_4 act1_2 act2_4 signs_band5_2_0)

private theorem signs_band5_3_0 :
    ∀ i j k r, 0 < scale t6_8 t2_4 t5_8 (tables0 i) j k r := by
  decide +kernel

theorem band5_3 : Covers band5 ⟨6,8⟩ ⟨2,4⟩ ⟨5,8⟩ :=
  one band5_ok
    (terminal act6_8 act2_4 act5_8 signs_band5_3_0)

private theorem signs_band5_4_0 :
    ∀ i j k r, 0 < scale t12_16 t6_8 t5_8 (tables0 i) j k r := by
  decide +kernel

theorem band5_4 : Covers band5 ⟨12,16⟩ ⟨6,8⟩ ⟨5,8⟩ :=
  one band5_ok
    (terminal act12_16 act6_8 act5_8 signs_band5_4_0)

private theorem signs_band5_5_0 :
    ∀ i j k r, 0 < scale t12_16 t14_16 t5_8 (tables0 i) j k r := by
  decide +kernel

theorem band5_5 : Covers band5 ⟨12,16⟩ ⟨14,16⟩ ⟨5,8⟩ :=
  one band5_ok
    (terminal act12_16 act14_16 act5_8 signs_band5_5_0)

private theorem signs_band5_6_0 :
    ∀ i j k r, 0 < scale t52_64 t28_32 t10_16 (tables0 i) j k r := by
  decide +kernel

theorem band5_6 : Covers band5 ⟨52,64⟩ ⟨28,32⟩ ⟨10,16⟩ :=
  one band5_ok
    (terminal act52_64 act28_32 act10_16 signs_band5_6_0)

private theorem signs_band5_7_0 :
    ∀ i j k r, 0 < scale t104_128 t29_32 t20_32 (tables0 i) j k r := by
  decide +kernel

theorem band5_7 : Covers band5 ⟨104,128⟩ ⟨29,32⟩ ⟨20,32⟩ :=
  one band5_ok
    (terminal act104_128 act29_32 act20_32 signs_band5_7_0)

private theorem signs_band5_8_0 :
    ∀ i j k r, 0 < scale t52_64 t29_32 t21_32 (tables0 i) j k r := by
  decide +kernel

theorem band5_8 : Covers band5 ⟨52,64⟩ ⟨29,32⟩ ⟨21,32⟩ :=
  one band5_ok
    (terminal act52_64 act29_32 act21_32 signs_band5_8_0)

private theorem signs_band5_9_0 :
    ∀ i j k r, 0 < scale t52_64 t14_16 t11_16 (tables0 i) j k r := by
  decide +kernel

theorem band5_9 : Covers band5 ⟨52,64⟩ ⟨14,16⟩ ⟨11,16⟩ :=
  one band5_ok
    (terminal act52_64 act14_16 act11_16 signs_band5_9_0)

private theorem signs_band5_10_0 :
    ∀ i j k r, 0 < scale t26_32 t30_32 t11_16 (tables0 i) j k r := by
  decide +kernel

theorem band5_10 : Covers band5 ⟨26,32⟩ ⟨30,32⟩ ⟨11,16⟩ :=
  one band5_ok
    (terminal act26_32 act30_32 act11_16 signs_band5_10_0)

private theorem signs_band5_11_0 :
    ∀ i j k r, 0 < scale t108_128 t15_16 t46_64 (tables0 i) j k r := by
  decide +kernel

theorem band5_11 : Covers band5 ⟨108,128⟩ ⟨15,16⟩ ⟨46,64⟩ :=
  one band5_ok
    (terminal act108_128 act15_16 act46_64 signs_band5_11_0)

private theorem signs_band5_12_0 :
    ∀ i j k r, 0 < scale t27_32 t15_16 t47_64 (tables0 i) j k r := by
  decide +kernel

theorem band5_12 : Covers band5 ⟨27,32⟩ ⟨15,16⟩ ⟨47,64⟩ :=
  one band5_ok
    (terminal act27_32 act15_16 act47_64 signs_band5_12_0)

private theorem signs_band5_13_0 :
    ∀ i j k r, 0 < scale t2_4 t1_2 t3_4 (tables0 i) j k r := by
  decide +kernel

theorem band5_13 : Covers band5 ⟨2,4⟩ ⟨1,2⟩ ⟨3,4⟩ :=
  one band5_ok
    (terminal act2_4 act1_2 act3_4 signs_band5_13_0)

private theorem signs_band5_14_0 :
    ∀ i j k r, 0 < scale t6_8 t1_2 t3_4 (tables0 i) j k r := by
  decide +kernel

theorem band5_14 : Covers band5 ⟨6,8⟩ ⟨1,2⟩ ⟨3,4⟩ :=
  one band5_ok
    (terminal act6_8 act1_2 act3_4 signs_band5_14_0)

private theorem signs_band5_15_0 :
    ∀ i j k r, 0 < scale t7_8 t1_2 t3_4 (tables0 i) j k r := by
  decide +kernel

theorem band5_15 : Covers band5 ⟨7,8⟩ ⟨1,2⟩ ⟨3,4⟩ :=
  one band5_ok
    (terminal act7_8 act1_2 act3_4 signs_band5_15_0)

end RA18.Fourth.Spin.Wave.T21
