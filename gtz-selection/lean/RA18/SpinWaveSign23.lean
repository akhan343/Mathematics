module
public import RA18.SpinWaveMaps
public import RA18.SpinWaveT23
@[expose] public section
/-! Check every box using test 23. -/
noncomputable section
namespace RA18.Fourth.Spin.Wave.T23
open Box Map Blend
set_option maxHeartbeats 20000000
set_option maxRecDepth 26000

private theorem signs_band5_0_0 :
    ∀ i j k r, 0 < scale t1_2 t0_2 t1_2 (tables0 i) j k r := by
  decide +kernel

private theorem signs_band5_0_1 :
    ∀ i j k r, 0 < scale t1_2 t0_2 t1_2 (tables1 i) j k r := by
  decide +kernel

theorem band5_0 : Covers band5 ⟨1,2⟩ ⟨0,2⟩ ⟨1,2⟩ :=
  two band5_ok
    (terminal act1_2 act0_2 act1_2 signs_band5_0_0)
    (terminal act1_2 act0_2 act1_2 signs_band5_0_1)

end RA18.Fourth.Spin.Wave.T23
