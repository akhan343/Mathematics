module
public import RA18.SpinWaveMaps
public import RA18.SpinWaveT9
@[expose] public section
/-! Check every box using test 9. -/
noncomputable section
namespace RA18.Fourth.Spin.Wave.T9
open Box Map Blend
set_option maxHeartbeats 20000000
set_option maxRecDepth 26000

private theorem signs_band2_0_0 :
    ∀ i j k r, 0 < scale t1_2 t0_1 t0_2 (tables0 i) j k r := by
  decide +kernel

private theorem signs_band2_0_1 :
    ∀ i j k r, 0 < scale t1_2 t0_1 t0_2 (tables1 i) j k r := by
  decide +kernel

theorem band2_0 : Covers band2 ⟨1,2⟩ ⟨0,1⟩ ⟨0,2⟩ :=
  two band2_ok
    (terminal act1_2 act0_1 act0_2 signs_band2_0_0)
    (terminal act1_2 act0_1 act0_2 signs_band2_0_1)

end RA18.Fourth.Spin.Wave.T9
