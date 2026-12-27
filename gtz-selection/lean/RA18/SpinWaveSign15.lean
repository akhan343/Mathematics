module
public import RA18.SpinWaveMaps
public import RA18.SpinWaveT15
@[expose] public section
/-! Check every box using test 15. -/
noncomputable section
namespace RA18.Fourth.Spin.Wave.T15
open Box Map Blend
set_option maxHeartbeats 20000000
set_option maxRecDepth 26000

private theorem signs_band4_0_0 :
    ∀ i j k r, 0 < scale t15_16 t7_8 t9_16 (tables0 i) j k r := by
  decide +kernel

private theorem signs_band4_0_1 :
    ∀ i j k r, 0 < scale t15_16 t7_8 t9_16 (tables1 i) j k r := by
  decide +kernel

theorem band4_0 : Covers band4 ⟨15,16⟩ ⟨7,8⟩ ⟨9,16⟩ :=
  two band4_ok
    (terminal act15_16 act7_8 act9_16 signs_band4_0_0)
    (terminal act15_16 act7_8 act9_16 signs_band4_0_1)

end RA18.Fourth.Spin.Wave.T15
