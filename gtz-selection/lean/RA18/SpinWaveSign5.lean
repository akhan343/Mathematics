module
public import RA18.SpinWaveMaps
public import RA18.SpinWaveT5
@[expose] public section
/-! Check every box using test 5. -/
noncomputable section
namespace RA18.Fourth.Spin.Wave.T5
open Box Map Blend
set_option maxHeartbeats 20000000
set_option maxRecDepth 26000

private theorem signs_band2_0_0 :
    ∀ i j k r, 0 < scale t0_2 t0_1 t0_2 (tables0 i) j k r := by
  decide +kernel

theorem band2_0 : Covers band2 ⟨0,2⟩ ⟨0,1⟩ ⟨0,2⟩ :=
  one band2_ok
    (terminal act0_2 act0_1 act0_2 signs_band2_0_0)

private theorem signs_band2_1_0 :
    ∀ i j k r, 0 < scale t0_2 t1_2 t1_2 (tables0 i) j k r := by
  decide +kernel

theorem band2_1 : Covers band2 ⟨0,2⟩ ⟨1,2⟩ ⟨1,2⟩ :=
  one band2_ok
    (terminal act0_2 act1_2 act1_2 signs_band2_1_0)

private theorem signs_band2_2_0 :
    ∀ i j k r, 0 < scale t2_4 t1_2 t8_16 (tables0 i) j k r := by
  decide +kernel

theorem band2_2 : Covers band2 ⟨2,4⟩ ⟨1,2⟩ ⟨8,16⟩ :=
  one band2_ok
    (terminal act2_4 act1_2 act8_16 signs_band2_2_0)

private theorem signs_band2_3_0 :
    ∀ i j k r, 0 < scale t2_4 t1_2 t9_16 (tables0 i) j k r := by
  decide +kernel

theorem band2_3 : Covers band2 ⟨2,4⟩ ⟨1,2⟩ ⟨9,16⟩ :=
  one band2_ok
    (terminal act2_4 act1_2 act9_16 signs_band2_3_0)

end RA18.Fourth.Spin.Wave.T5
