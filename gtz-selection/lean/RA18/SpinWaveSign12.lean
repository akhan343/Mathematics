module
public import RA18.SpinWaveMaps
public import RA18.SpinWaveT12
@[expose] public section
/-! Check every box using test 12. -/
noncomputable section
namespace RA18.Fourth.Spin.Wave.T12
open Box Map Blend
set_option maxHeartbeats 20000000
set_option maxRecDepth 26000

private theorem signs_band3_0_0 :
    ∀ i j k r, 0 < scale t1_4 t31_32 t3_8 (tables0 i) j k r := by
  decide +kernel

private theorem signs_band3_0_1 :
    ∀ i j k r, 0 < scale t1_4 t31_32 t3_8 (tables1 i) j k r := by
  decide +kernel

theorem band3_0 : Covers band3 ⟨1,4⟩ ⟨31,32⟩ ⟨3,8⟩ :=
  two band3_ok
    (terminal act1_4 act31_32 act3_8 signs_band3_0_0)
    (terminal act1_4 act31_32 act3_8 signs_band3_0_1)

private theorem signs_band3_1_0 :
    ∀ i j k r, 0 < scale t1_2 t0_1 t1_4 (tables0 i) j k r := by
  decide +kernel

private theorem signs_band3_1_1 :
    ∀ i j k r, 0 < scale t1_2 t0_1 t1_4 (tables1 i) j k r := by
  decide +kernel

theorem band3_1 : Covers band3 ⟨1,2⟩ ⟨0,1⟩ ⟨1,4⟩ :=
  two band3_ok
    (terminal act1_2 act0_1 act1_4 signs_band3_1_0)
    (terminal act1_2 act0_1 act1_4 signs_band3_1_1)

private theorem signs_band3_2_0 :
    ∀ i j k r, 0 < scale t0_2 t0_1 t1_2 (tables0 i) j k r := by
  decide +kernel

private theorem signs_band3_2_1 :
    ∀ i j k r, 0 < scale t0_2 t0_1 t1_2 (tables1 i) j k r := by
  decide +kernel

theorem band3_2 : Covers band3 ⟨0,2⟩ ⟨0,1⟩ ⟨1,2⟩ :=
  two band3_ok
    (terminal act0_2 act0_1 act1_2 signs_band3_2_0)
    (terminal act0_2 act0_1 act1_2 signs_band3_2_1)

end RA18.Fourth.Spin.Wave.T12
