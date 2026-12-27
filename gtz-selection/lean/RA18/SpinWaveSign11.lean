module
public import RA18.SpinWaveMaps
public import RA18.SpinWaveT11
@[expose] public section
/-! Check every box using test 11. -/
noncomputable section
namespace RA18.Fourth.Spin.Wave.T11
open Box Map Blend
set_option maxHeartbeats 20000000
set_option maxRecDepth 26000

private theorem signs_band3_0_0 :
    ∀ i j k r, 0 < scale t0_2 t0_2 t0_2 (tables0 i) j k r := by
  decide +kernel

private theorem signs_band3_0_1 :
    ∀ i j k r, 0 < scale t0_2 t0_2 t0_2 (tables1 i) j k r := by
  decide +kernel

theorem band3_0 : Covers band3 ⟨0,2⟩ ⟨0,2⟩ ⟨0,2⟩ :=
  two band3_ok
    (terminal act0_2 act0_2 act0_2 signs_band3_0_0)
    (terminal act0_2 act0_2 act0_2 signs_band3_0_1)

private theorem signs_band3_1_0 :
    ∀ i j k r, 0 < scale t0_2 t1_2 t0_4 (tables0 i) j k r := by
  decide +kernel

private theorem signs_band3_1_1 :
    ∀ i j k r, 0 < scale t0_2 t1_2 t0_4 (tables1 i) j k r := by
  decide +kernel

theorem band3_1 : Covers band3 ⟨0,2⟩ ⟨1,2⟩ ⟨0,4⟩ :=
  two band3_ok
    (terminal act0_2 act1_2 act0_4 signs_band3_1_0)
    (terminal act0_2 act1_2 act0_4 signs_band3_1_1)

private theorem signs_band3_2_0 :
    ∀ i j k r, 0 < scale t0_2 t2_4 t1_4 (tables0 i) j k r := by
  decide +kernel

private theorem signs_band3_2_1 :
    ∀ i j k r, 0 < scale t0_2 t2_4 t1_4 (tables1 i) j k r := by
  decide +kernel

theorem band3_2 : Covers band3 ⟨0,2⟩ ⟨2,4⟩ ⟨1,4⟩ :=
  two band3_ok
    (terminal act0_2 act2_4 act1_4 signs_band3_2_0)
    (terminal act0_2 act2_4 act1_4 signs_band3_2_1)

private theorem signs_band3_3_0 :
    ∀ i j k r, 0 < scale t0_2 t6_8 t1_4 (tables0 i) j k r := by
  decide +kernel

private theorem signs_band3_3_1 :
    ∀ i j k r, 0 < scale t0_2 t6_8 t1_4 (tables1 i) j k r := by
  decide +kernel

theorem band3_3 : Covers band3 ⟨0,2⟩ ⟨6,8⟩ ⟨1,4⟩ :=
  two band3_ok
    (terminal act0_2 act6_8 act1_4 signs_band3_3_0)
    (terminal act0_2 act6_8 act1_4 signs_band3_3_1)

private theorem signs_band3_4_0 :
    ∀ i j k r, 0 < scale t0_2 t14_16 t1_4 (tables0 i) j k r := by
  decide +kernel

private theorem signs_band3_4_1 :
    ∀ i j k r, 0 < scale t0_2 t14_16 t1_4 (tables1 i) j k r := by
  decide +kernel

theorem band3_4 : Covers band3 ⟨0,2⟩ ⟨14,16⟩ ⟨1,4⟩ :=
  two band3_ok
    (terminal act0_2 act14_16 act1_4 signs_band3_4_0)
    (terminal act0_2 act14_16 act1_4 signs_band3_4_1)

private theorem signs_band3_5_0 :
    ∀ i j k r, 0 < scale t0_2 t30_32 t1_4 (tables0 i) j k r := by
  decide +kernel

private theorem signs_band3_5_1 :
    ∀ i j k r, 0 < scale t0_2 t30_32 t1_4 (tables1 i) j k r := by
  decide +kernel

theorem band3_5 : Covers band3 ⟨0,2⟩ ⟨30,32⟩ ⟨1,4⟩ :=
  two band3_ok
    (terminal act0_2 act30_32 act1_4 signs_band3_5_0)
    (terminal act0_2 act30_32 act1_4 signs_band3_5_1)

private theorem signs_band3_6_0 :
    ∀ i j k r, 0 < scale t0_2 t31_32 t2_8 (tables0 i) j k r := by
  decide +kernel

private theorem signs_band3_6_1 :
    ∀ i j k r, 0 < scale t0_2 t31_32 t2_8 (tables1 i) j k r := by
  decide +kernel

theorem band3_6 : Covers band3 ⟨0,2⟩ ⟨31,32⟩ ⟨2,8⟩ :=
  two band3_ok
    (terminal act0_2 act31_32 act2_8 signs_band3_6_0)
    (terminal act0_2 act31_32 act2_8 signs_band3_6_1)

private theorem signs_band3_7_0 :
    ∀ i j k r, 0 < scale t0_4 t31_32 t3_8 (tables0 i) j k r := by
  decide +kernel

private theorem signs_band3_7_1 :
    ∀ i j k r, 0 < scale t0_4 t31_32 t3_8 (tables1 i) j k r := by
  decide +kernel

theorem band3_7 : Covers band3 ⟨0,4⟩ ⟨31,32⟩ ⟨3,8⟩ :=
  two band3_ok
    (terminal act0_4 act31_32 act3_8 signs_band3_7_0)
    (terminal act0_4 act31_32 act3_8 signs_band3_7_1)

end RA18.Fourth.Spin.Wave.T11
