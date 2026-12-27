module
public import RA18.SpinWaveMaps
public import RA18.SpinWaveT19
@[expose] public section
/-! Check every box using test 19. -/
noncomputable section
namespace RA18.Fourth.Spin.Wave.T19
open Box Map Blend
set_option maxHeartbeats 20000000
set_option maxRecDepth 26000

private theorem signs_band4_0_0 :
    ∀ i j k r, 0 < scale t0_1 t0_2 t1_2 (tables0 i) j k r := by
  decide +kernel

private theorem signs_band4_0_1 :
    ∀ i j k r, 0 < scale t0_1 t0_2 t1_2 (tables1 i) j k r := by
  decide +kernel

theorem band4_0 : Covers band4 ⟨0,1⟩ ⟨0,2⟩ ⟨1,2⟩ :=
  two band4_ok
    (terminal act0_1 act0_2 act1_2 signs_band4_0_0)
    (terminal act0_1 act0_2 act1_2 signs_band4_0_1)

end RA18.Fourth.Spin.Wave.T19
