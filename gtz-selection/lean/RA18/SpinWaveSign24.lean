module
public import RA18.SpinWaveMaps
public import RA18.SpinWaveT24
@[expose] public section
/-! Check every box using test 24. -/
noncomputable section
namespace RA18.Fourth.Spin.Wave.T24
open Box Map Blend
set_option maxHeartbeats 20000000
set_option maxRecDepth 26000

private theorem signs_band5_0_0 :
    ∀ i j k r, 0 < scale t13_16 t6_8 t5_8 (tables0 i) j k r := by
  decide +kernel

private theorem signs_band5_0_1 :
    ∀ i j k r, 0 < scale t13_16 t6_8 t5_8 (tables1 i) j k r := by
  decide +kernel

theorem band5_0 : Covers band5 ⟨13,16⟩ ⟨6,8⟩ ⟨5,8⟩ :=
  two band5_ok
    (terminal act13_16 act6_8 act5_8 signs_band5_0_0)
    (terminal act13_16 act6_8 act5_8 signs_band5_0_1)

private theorem signs_band5_1_0 :
    ∀ i j k r, 0 < scale t53_64 t14_16 t5_8 (tables0 i) j k r := by
  decide +kernel

private theorem signs_band5_1_1 :
    ∀ i j k r, 0 < scale t53_64 t14_16 t5_8 (tables1 i) j k r := by
  decide +kernel

theorem band5_1 : Covers band5 ⟨53,64⟩ ⟨14,16⟩ ⟨5,8⟩ :=
  two band5_ok
    (terminal act53_64 act14_16 act5_8 signs_band5_1_0)
    (terminal act53_64 act14_16 act5_8 signs_band5_1_1)

private theorem signs_band5_2_0 :
    ∀ i j k r, 0 < scale t106_128 t60_64 t10_16 (tables0 i) j k r := by
  decide +kernel

private theorem signs_band5_2_1 :
    ∀ i j k r, 0 < scale t106_128 t60_64 t10_16 (tables1 i) j k r := by
  decide +kernel

theorem band5_2 : Covers band5 ⟨106,128⟩ ⟨60,64⟩ ⟨10,16⟩ :=
  two band5_ok
    (terminal act106_128 act60_64 act10_16 signs_band5_2_0)
    (terminal act106_128 act60_64 act10_16 signs_band5_2_1)

private theorem signs_band5_3_0 :
    ∀ i j k r, 0 < scale t27_32 t14_16 t5_8 (tables0 i) j k r := by
  decide +kernel

private theorem signs_band5_3_1 :
    ∀ i j k r, 0 < scale t27_32 t14_16 t5_8 (tables1 i) j k r := by
  decide +kernel

theorem band5_3 : Covers band5 ⟨27,32⟩ ⟨14,16⟩ ⟨5,8⟩ :=
  two band5_ok
    (terminal act27_32 act14_16 act5_8 signs_band5_3_0)
    (terminal act27_32 act14_16 act5_8 signs_band5_3_1)

private theorem signs_band5_4_0 :
    ∀ i j k r, 0 < scale t27_32 t15_16 t22_32 (tables0 i) j k r := by
  decide +kernel

private theorem signs_band5_4_1 :
    ∀ i j k r, 0 < scale t27_32 t15_16 t22_32 (tables1 i) j k r := by
  decide +kernel

theorem band5_4 : Covers band5 ⟨27,32⟩ ⟨15,16⟩ ⟨22,32⟩ :=
  two band5_ok
    (terminal act27_32 act15_16 act22_32 signs_band5_4_0)
    (terminal act27_32 act15_16 act22_32 signs_band5_4_1)

private theorem signs_band5_5_0 :
    ∀ i j k r, 0 < scale t109_128 t15_16 t46_64 (tables0 i) j k r := by
  decide +kernel

private theorem signs_band5_5_1 :
    ∀ i j k r, 0 < scale t109_128 t15_16 t46_64 (tables1 i) j k r := by
  decide +kernel

theorem band5_5 : Covers band5 ⟨109,128⟩ ⟨15,16⟩ ⟨46,64⟩ :=
  two band5_ok
    (terminal act109_128 act15_16 act46_64 signs_band5_5_0)
    (terminal act109_128 act15_16 act46_64 signs_band5_5_1)

private theorem signs_band5_6_0 :
    ∀ i j k r, 0 < scale t55_64 t15_16 t46_64 (tables0 i) j k r := by
  decide +kernel

private theorem signs_band5_6_1 :
    ∀ i j k r, 0 < scale t55_64 t15_16 t46_64 (tables1 i) j k r := by
  decide +kernel

theorem band5_6 : Covers band5 ⟨55,64⟩ ⟨15,16⟩ ⟨46,64⟩ :=
  two band5_ok
    (terminal act55_64 act15_16 act46_64 signs_band5_6_0)
    (terminal act55_64 act15_16 act46_64 signs_band5_6_1)

private theorem signs_band5_7_0 :
    ∀ i j k r, 0 < scale t14_16 t1_2 t5_8 (tables0 i) j k r := by
  decide +kernel

private theorem signs_band5_7_1 :
    ∀ i j k r, 0 < scale t14_16 t1_2 t5_8 (tables1 i) j k r := by
  decide +kernel

theorem band5_7 : Covers band5 ⟨14,16⟩ ⟨1,2⟩ ⟨5,8⟩ :=
  two band5_ok
    (terminal act14_16 act1_2 act5_8 signs_band5_7_0)
    (terminal act14_16 act1_2 act5_8 signs_band5_7_1)

end RA18.Fourth.Spin.Wave.T24
