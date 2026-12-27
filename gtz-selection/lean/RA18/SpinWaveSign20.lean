module
public import RA18.SpinWaveMaps
public import RA18.SpinWaveT20
@[expose] public section
/-! Check every box using test 20. -/
noncomputable section
namespace RA18.Fourth.Spin.Wave.T20
open Box Map Blend
set_option maxHeartbeats 20000000
set_option maxRecDepth 26000

private theorem signs_band4_0_0 :
    ∀ i j k r, 0 < scale t27_32 t31_32 t10_16 (tables0 i) j k r := by
  decide +kernel

private theorem signs_band4_0_1 :
    ∀ i j k r, 0 < scale t27_32 t31_32 t10_16 (tables1 i) j k r := by
  decide +kernel

theorem band4_0 : Covers band4 ⟨27,32⟩ ⟨31,32⟩ ⟨10,16⟩ :=
  two band4_ok
    (terminal act27_32 act31_32 act10_16 signs_band4_0_0)
    (terminal act27_32 act31_32 act10_16 signs_band4_0_1)

private theorem signs_band4_1_0 :
    ∀ i j k r, 0 < scale t27_32 t31_32 t11_16 (tables0 i) j k r := by
  decide +kernel

private theorem signs_band4_1_1 :
    ∀ i j k r, 0 < scale t27_32 t31_32 t11_16 (tables1 i) j k r := by
  decide +kernel

theorem band4_1 : Covers band4 ⟨27,32⟩ ⟨31,32⟩ ⟨11,16⟩ :=
  two band4_ok
    (terminal act27_32 act31_32 act11_16 signs_band4_1_0)
    (terminal act27_32 act31_32 act11_16 signs_band4_1_1)

private theorem signs_band4_2_0 :
    ∀ i j k r, 0 < scale t28_32 t7_8 t9_16 (tables0 i) j k r := by
  decide +kernel

private theorem signs_band4_2_1 :
    ∀ i j k r, 0 < scale t28_32 t7_8 t9_16 (tables1 i) j k r := by
  decide +kernel

theorem band4_2 : Covers band4 ⟨28,32⟩ ⟨7,8⟩ ⟨9,16⟩ :=
  two band4_ok
    (terminal act28_32 act7_8 act9_16 signs_band4_2_0)
    (terminal act28_32 act7_8 act9_16 signs_band4_2_1)

private theorem signs_band4_3_0 :
    ∀ i j k r, 0 < scale t14_16 t3_4 t5_8 (tables0 i) j k r := by
  decide +kernel

private theorem signs_band4_3_1 :
    ∀ i j k r, 0 < scale t14_16 t3_4 t5_8 (tables1 i) j k r := by
  decide +kernel

theorem band4_3 : Covers band4 ⟨14,16⟩ ⟨3,4⟩ ⟨5,8⟩ :=
  two band4_ok
    (terminal act14_16 act3_4 act5_8 signs_band4_3_0)
    (terminal act14_16 act3_4 act5_8 signs_band4_3_1)

end RA18.Fourth.Spin.Wave.T20
