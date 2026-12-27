module
public import RA18.SpinWaveMaps
public import RA18.SpinWaveT10
@[expose] public section
/-! Check every box using test 10. -/
noncomputable section
namespace RA18.Fourth.Spin.Wave.T10
open Box Map Blend
set_option maxHeartbeats 20000000
set_option maxRecDepth 26000

private theorem signs_band3_0_0 :
    ∀ i j k r, 0 < scale t1_2 t0_1 t0_4 (tables0 i) j k r := by
  decide +kernel

private theorem signs_band3_0_1 :
    ∀ i j k r, 0 < scale t1_2 t0_1 t0_4 (tables1 i) j k r := by
  decide +kernel

theorem band3_0 : Covers band3 ⟨1,2⟩ ⟨0,1⟩ ⟨0,4⟩ :=
  two band3_ok
    (terminal act1_2 act0_1 act0_4 signs_band3_0_0)
    (terminal act1_2 act0_1 act0_4 signs_band3_0_1)

private theorem signs_band3_1_0 :
    ∀ i j k r, 0 < scale t1_2 t0_1 t1_2 (tables0 i) j k r := by
  decide +kernel

private theorem signs_band3_1_1 :
    ∀ i j k r, 0 < scale t1_2 t0_1 t1_2 (tables1 i) j k r := by
  decide +kernel

theorem band3_1 : Covers band3 ⟨1,2⟩ ⟨0,1⟩ ⟨1,2⟩ :=
  two band3_ok
    (terminal act1_2 act0_1 act1_2 signs_band3_1_0)
    (terminal act1_2 act0_1 act1_2 signs_band3_1_1)

end RA18.Fourth.Spin.Wave.T10
