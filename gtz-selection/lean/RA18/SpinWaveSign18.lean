module
public import RA18.SpinWaveMaps
public import RA18.SpinWaveT18
@[expose] public section
/-! Check every box using test 18. -/
noncomputable section
namespace RA18.Fourth.Spin.Wave.T18
open Box Map Blend
set_option maxHeartbeats 20000000
set_option maxRecDepth 26000

private theorem signs_band4_0_0 :
    ∀ i j k r, 0 < scale t6_8 t6_8 t2_4 (tables0 i) j k r := by
  decide +kernel

private theorem signs_band4_0_1 :
    ∀ i j k r, 0 < scale t6_8 t6_8 t2_4 (tables1 i) j k r := by
  decide +kernel

theorem band4_0 : Covers band4 ⟨6,8⟩ ⟨6,8⟩ ⟨2,4⟩ :=
  two band4_ok
    (terminal act6_8 act6_8 act2_4 signs_band4_0_0)
    (terminal act6_8 act6_8 act2_4 signs_band4_0_1)

private theorem signs_band4_1_0 :
    ∀ i j k r, 0 < scale t12_16 t7_8 t4_8 (tables0 i) j k r := by
  decide +kernel

private theorem signs_band4_1_1 :
    ∀ i j k r, 0 < scale t12_16 t7_8 t4_8 (tables1 i) j k r := by
  decide +kernel

theorem band4_1 : Covers band4 ⟨12,16⟩ ⟨7,8⟩ ⟨4,8⟩ :=
  two band4_ok
    (terminal act12_16 act7_8 act4_8 signs_band4_1_0)
    (terminal act12_16 act7_8 act4_8 signs_band4_1_1)

private theorem signs_band4_2_0 :
    ∀ i j k r, 0 < scale t12_16 t7_8 t10_16 (tables0 i) j k r := by
  decide +kernel

private theorem signs_band4_2_1 :
    ∀ i j k r, 0 < scale t12_16 t7_8 t10_16 (tables1 i) j k r := by
  decide +kernel

theorem band4_2 : Covers band4 ⟨12,16⟩ ⟨7,8⟩ ⟨10,16⟩ :=
  two band4_ok
    (terminal act12_16 act7_8 act10_16 signs_band4_2_0)
    (terminal act12_16 act7_8 act10_16 signs_band4_2_1)

private theorem signs_band4_3_0 :
    ∀ i j k r, 0 < scale t13_16 t7_8 t4_8 (tables0 i) j k r := by
  decide +kernel

private theorem signs_band4_3_1 :
    ∀ i j k r, 0 < scale t13_16 t7_8 t4_8 (tables1 i) j k r := by
  decide +kernel

theorem band4_3 : Covers band4 ⟨13,16⟩ ⟨7,8⟩ ⟨4,8⟩ :=
  two band4_ok
    (terminal act13_16 act7_8 act4_8 signs_band4_3_0)
    (terminal act13_16 act7_8 act4_8 signs_band4_3_1)

private theorem signs_band4_4_0 :
    ∀ i j k r, 0 < scale t13_16 t14_16 t5_8 (tables0 i) j k r := by
  decide +kernel

private theorem signs_band4_4_1 :
    ∀ i j k r, 0 < scale t13_16 t14_16 t5_8 (tables1 i) j k r := by
  decide +kernel

theorem band4_4 : Covers band4 ⟨13,16⟩ ⟨14,16⟩ ⟨5,8⟩ :=
  two band4_ok
    (terminal act13_16 act14_16 act5_8 signs_band4_4_0)
    (terminal act13_16 act14_16 act5_8 signs_band4_4_1)

private theorem signs_band4_5_0 :
    ∀ i j k r, 0 < scale t13_16 t30_32 t5_8 (tables0 i) j k r := by
  decide +kernel

private theorem signs_band4_5_1 :
    ∀ i j k r, 0 < scale t13_16 t30_32 t5_8 (tables1 i) j k r := by
  decide +kernel

theorem band4_5 : Covers band4 ⟨13,16⟩ ⟨30,32⟩ ⟨5,8⟩ :=
  two band4_ok
    (terminal act13_16 act30_32 act5_8 signs_band4_5_0)
    (terminal act13_16 act30_32 act5_8 signs_band4_5_1)

private theorem signs_band4_6_0 :
    ∀ i j k r, 0 < scale t26_32 t31_32 t10_16 (tables0 i) j k r := by
  decide +kernel

private theorem signs_band4_6_1 :
    ∀ i j k r, 0 < scale t26_32 t31_32 t10_16 (tables1 i) j k r := by
  decide +kernel

theorem band4_6 : Covers band4 ⟨26,32⟩ ⟨31,32⟩ ⟨10,16⟩ :=
  two band4_ok
    (terminal act26_32 act31_32 act10_16 signs_band4_6_0)
    (terminal act26_32 act31_32 act10_16 signs_band4_6_1)

end RA18.Fourth.Spin.Wave.T18
