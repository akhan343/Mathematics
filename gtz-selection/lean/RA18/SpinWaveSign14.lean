module
public import RA18.SpinWaveMaps
public import RA18.SpinWaveT14
@[expose] public section
/-! Check every box using test 14. -/
noncomputable section
namespace RA18.Fourth.Spin.Wave.T14
open Box Map Blend
set_option maxHeartbeats 20000000
set_option maxRecDepth 26000

private theorem signs_band4_0_0 :
    ∀ i j k r, 0 < scale t26_32 t31_32 t11_16 (tables0 i) j k r := by
  decide +kernel

private theorem signs_band4_0_1 :
    ∀ i j k r, 0 < scale t26_32 t31_32 t11_16 (tables1 i) j k r := by
  decide +kernel

theorem band4_0 : Covers band4 ⟨26,32⟩ ⟨31,32⟩ ⟨11,16⟩ :=
  two band4_ok
    (terminal act26_32 act31_32 act11_16 signs_band4_0_0)
    (terminal act26_32 act31_32 act11_16 signs_band4_0_1)

private theorem signs_band4_1_0 :
    ∀ i j k r, 0 < scale t3_4 t1_2 t3_4 (tables0 i) j k r := by
  decide +kernel

private theorem signs_band4_1_1 :
    ∀ i j k r, 0 < scale t3_4 t1_2 t3_4 (tables1 i) j k r := by
  decide +kernel

theorem band4_1 : Covers band4 ⟨3,4⟩ ⟨1,2⟩ ⟨3,4⟩ :=
  two band4_ok
    (terminal act3_4 act1_2 act3_4 signs_band4_1_0)
    (terminal act3_4 act1_2 act3_4 signs_band4_1_1)

end RA18.Fourth.Spin.Wave.T14
