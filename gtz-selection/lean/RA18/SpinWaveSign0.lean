module
public import RA18.SpinWaveMaps
public import RA18.SpinWaveT0
@[expose] public section
/-! Check every box using test 0. -/
noncomputable section
namespace RA18.Fourth.Spin.Wave.T0
open Box Map Blend
set_option maxHeartbeats 20000000
set_option maxRecDepth 26000

private theorem signs_band0_0_0 :
    ∀ i j k r, 0 < scale t0_2 t0_1 t1_2 (tables0 i) j k r := by
  decide +kernel

theorem band0_0 : Covers band0 ⟨0,2⟩ ⟨0,1⟩ ⟨1,2⟩ :=
  one band0_ok
    (terminal act0_2 act0_1 act1_2 signs_band0_0_0)

private theorem signs_band0_1_0 :
    ∀ i j k r, 0 < scale t2_4 t0_1 t3_4 (tables0 i) j k r := by
  decide +kernel

theorem band0_1 : Covers band0 ⟨2,4⟩ ⟨0,1⟩ ⟨3,4⟩ :=
  one band0_ok
    (terminal act2_4 act0_1 act3_4 signs_band0_1_0)

private theorem signs_band0_2_0 :
    ∀ i j k r, 0 < scale t6_8 t0_1 t3_4 (tables0 i) j k r := by
  decide +kernel

theorem band0_2 : Covers band0 ⟨6,8⟩ ⟨0,1⟩ ⟨3,4⟩ :=
  one band0_ok
    (terminal act6_8 act0_1 act3_4 signs_band0_2_0)

end RA18.Fourth.Spin.Wave.T0
