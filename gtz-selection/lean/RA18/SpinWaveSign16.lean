module
public import RA18.SpinWaveMaps
public import RA18.SpinWaveT16
@[expose] public section
/-! Check every box using test 16. -/
noncomputable section
namespace RA18.Fourth.Spin.Wave.T16
open Box Map Blend
set_option maxHeartbeats 20000000
set_option maxRecDepth 26000

private theorem signs_band4_0_0 :
    ∀ i j k r, 0 < scale t14_16 t3_4 t8_16 (tables0 i) j k r := by
  decide +kernel

private theorem signs_band4_0_1 :
    ∀ i j k r, 0 < scale t14_16 t3_4 t8_16 (tables1 i) j k r := by
  decide +kernel

theorem band4_0 : Covers band4 ⟨14,16⟩ ⟨3,4⟩ ⟨8,16⟩ :=
  two band4_ok
    (terminal act14_16 act3_4 act8_16 signs_band4_0_0)
    (terminal act14_16 act3_4 act8_16 signs_band4_0_1)

private theorem signs_band4_1_0 :
    ∀ i j k r, 0 < scale t7_8 t6_8 t9_16 (tables0 i) j k r := by
  decide +kernel

private theorem signs_band4_1_1 :
    ∀ i j k r, 0 < scale t7_8 t6_8 t9_16 (tables1 i) j k r := by
  decide +kernel

theorem band4_1 : Covers band4 ⟨7,8⟩ ⟨6,8⟩ ⟨9,16⟩ :=
  two band4_ok
    (terminal act7_8 act6_8 act9_16 signs_band4_1_0)
    (terminal act7_8 act6_8 act9_16 signs_band4_1_1)

private theorem signs_band4_2_0 :
    ∀ i j k r, 0 < scale t29_32 t7_8 t9_16 (tables0 i) j k r := by
  decide +kernel

private theorem signs_band4_2_1 :
    ∀ i j k r, 0 < scale t29_32 t7_8 t9_16 (tables1 i) j k r := by
  decide +kernel

theorem band4_2 : Covers band4 ⟨29,32⟩ ⟨7,8⟩ ⟨9,16⟩ :=
  two band4_ok
    (terminal act29_32 act7_8 act9_16 signs_band4_2_0)
    (terminal act29_32 act7_8 act9_16 signs_band4_2_1)

private theorem signs_band4_3_0 :
    ∀ i j k r, 0 < scale t15_16 t3_4 t5_8 (tables0 i) j k r := by
  decide +kernel

private theorem signs_band4_3_1 :
    ∀ i j k r, 0 < scale t15_16 t3_4 t5_8 (tables1 i) j k r := by
  decide +kernel

theorem band4_3 : Covers band4 ⟨15,16⟩ ⟨3,4⟩ ⟨5,8⟩ :=
  two band4_ok
    (terminal act15_16 act3_4 act5_8 signs_band4_3_0)
    (terminal act15_16 act3_4 act5_8 signs_band4_3_1)

end RA18.Fourth.Spin.Wave.T16
