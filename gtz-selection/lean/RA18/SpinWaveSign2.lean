module
public import RA18.SpinWaveMaps
public import RA18.SpinWaveT2
@[expose] public section
/-! Check every box using test 2. -/
noncomputable section
namespace RA18.Fourth.Spin.Wave.T2
open Box Map Blend
set_option maxHeartbeats 20000000
set_option maxRecDepth 26000

private theorem signs_band1_0_0 :
    ∀ i j k r, 0 < scale t0_2 t1_2 t1_2 (tables0 i) j k r := by
  decide +kernel

theorem band1_0 : Covers band1 ⟨0,2⟩ ⟨1,2⟩ ⟨1,2⟩ :=
  one band1_ok
    (terminal act0_2 act1_2 act1_2 signs_band1_0_0)

private theorem signs_band1_1_0 :
    ∀ i j k r, 0 < scale t2_4 t1_2 t2_4 (tables0 i) j k r := by
  decide +kernel

theorem band1_1 : Covers band1 ⟨2,4⟩ ⟨1,2⟩ ⟨2,4⟩ :=
  one band1_ok
    (terminal act2_4 act1_2 act2_4 signs_band1_1_0)

private theorem signs_band1_2_0 :
    ∀ i j k r, 0 < scale t6_8 t2_4 t2_4 (tables0 i) j k r := by
  decide +kernel

theorem band1_2 : Covers band1 ⟨6,8⟩ ⟨2,4⟩ ⟨2,4⟩ :=
  one band1_ok
    (terminal act6_8 act2_4 act2_4 signs_band1_2_0)

private theorem signs_band1_3_0 :
    ∀ i j k r, 0 < scale t2_4 t1_2 t3_4 (tables0 i) j k r := by
  decide +kernel

theorem band1_3 : Covers band1 ⟨2,4⟩ ⟨1,2⟩ ⟨3,4⟩ :=
  one band1_ok
    (terminal act2_4 act1_2 act3_4 signs_band1_3_0)

private theorem signs_band1_4_0 :
    ∀ i j k r, 0 < scale t6_8 t1_2 t3_4 (tables0 i) j k r := by
  decide +kernel

theorem band1_4 : Covers band1 ⟨6,8⟩ ⟨1,2⟩ ⟨3,4⟩ :=
  one band1_ok
    (terminal act6_8 act1_2 act3_4 signs_band1_4_0)

private theorem signs_band1_5_0 :
    ∀ i j k r, 0 < scale t7_8 t1_2 t3_4 (tables0 i) j k r := by
  decide +kernel

theorem band1_5 : Covers band1 ⟨7,8⟩ ⟨1,2⟩ ⟨3,4⟩ :=
  one band1_ok
    (terminal act7_8 act1_2 act3_4 signs_band1_5_0)

end RA18.Fourth.Spin.Wave.T2
