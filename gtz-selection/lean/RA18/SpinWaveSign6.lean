module
public import RA18.SpinWaveMaps
public import RA18.SpinWaveT6
@[expose] public section
/-! Check every box using test 6. -/
noncomputable section
namespace RA18.Fourth.Spin.Wave.T6
open Box Map Blend
set_option maxHeartbeats 20000000
set_option maxRecDepth 26000

private theorem signs_band2_0_0 :
    ∀ i j k r, 0 < scale t6_8 t1_2 t8_16 (tables0 i) j k r := by
  decide +kernel

private theorem signs_band2_0_1 :
    ∀ i j k r, 0 < scale t6_8 t1_2 t8_16 (tables1 i) j k r := by
  decide +kernel

theorem band2_0 : Covers band2 ⟨6,8⟩ ⟨1,2⟩ ⟨8,16⟩ :=
  two band2_ok
    (terminal act6_8 act1_2 act8_16 signs_band2_0_0)
    (terminal act6_8 act1_2 act8_16 signs_band2_0_1)

private theorem signs_band2_1_0 :
    ∀ i j k r, 0 < scale t6_8 t3_4 t9_16 (tables0 i) j k r := by
  decide +kernel

private theorem signs_band2_1_1 :
    ∀ i j k r, 0 < scale t6_8 t3_4 t9_16 (tables1 i) j k r := by
  decide +kernel

theorem band2_1 : Covers band2 ⟨6,8⟩ ⟨3,4⟩ ⟨9,16⟩ :=
  two band2_ok
    (terminal act6_8 act3_4 act9_16 signs_band2_1_0)
    (terminal act6_8 act3_4 act9_16 signs_band2_1_1)

private theorem signs_band2_2_0 :
    ∀ i j k r, 0 < scale t14_16 t3_4 t9_16 (tables0 i) j k r := by
  decide +kernel

private theorem signs_band2_2_1 :
    ∀ i j k r, 0 < scale t14_16 t3_4 t9_16 (tables1 i) j k r := by
  decide +kernel

theorem band2_2 : Covers band2 ⟨14,16⟩ ⟨3,4⟩ ⟨9,16⟩ :=
  two band2_ok
    (terminal act14_16 act3_4 act9_16 signs_band2_2_0)
    (terminal act14_16 act3_4 act9_16 signs_band2_2_1)

private theorem signs_band2_3_0 :
    ∀ i j k r, 0 < scale t1_2 t1_2 t5_8 (tables0 i) j k r := by
  decide +kernel

private theorem signs_band2_3_1 :
    ∀ i j k r, 0 < scale t1_2 t1_2 t5_8 (tables1 i) j k r := by
  decide +kernel

theorem band2_3 : Covers band2 ⟨1,2⟩ ⟨1,2⟩ ⟨5,8⟩ :=
  two band2_ok
    (terminal act1_2 act1_2 act5_8 signs_band2_3_0)
    (terminal act1_2 act1_2 act5_8 signs_band2_3_1)

private theorem signs_band2_4_0 :
    ∀ i j k r, 0 < scale t1_2 t1_2 t3_4 (tables0 i) j k r := by
  decide +kernel

private theorem signs_band2_4_1 :
    ∀ i j k r, 0 < scale t1_2 t1_2 t3_4 (tables1 i) j k r := by
  decide +kernel

theorem band2_4 : Covers band2 ⟨1,2⟩ ⟨1,2⟩ ⟨3,4⟩ :=
  two band2_ok
    (terminal act1_2 act1_2 act3_4 signs_band2_4_0)
    (terminal act1_2 act1_2 act3_4 signs_band2_4_1)

end RA18.Fourth.Spin.Wave.T6
