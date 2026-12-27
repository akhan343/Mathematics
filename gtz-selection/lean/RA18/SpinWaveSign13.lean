module
public import RA18.SpinWaveMaps
public import RA18.SpinWaveT13
@[expose] public section
/-! Check every box using test 13. -/
noncomputable section
namespace RA18.Fourth.Spin.Wave.T13
open Box Map Blend
set_option maxHeartbeats 20000000
set_option maxRecDepth 26000

private theorem signs_band4_0_0 :
    ∀ i j k r, 0 < scale t0_2 t0_1 t0_2 (tables0 i) j k r := by
  decide +kernel

theorem band4_0 : Covers band4 ⟨0,2⟩ ⟨0,1⟩ ⟨0,2⟩ :=
  one band4_ok
    (terminal act0_2 act0_1 act0_2 signs_band4_0_0)

private theorem signs_band4_1_0 :
    ∀ i j k r, 0 < scale t0_2 t1_2 t1_2 (tables0 i) j k r := by
  decide +kernel

theorem band4_1 : Covers band4 ⟨0,2⟩ ⟨1,2⟩ ⟨1,2⟩ :=
  one band4_ok
    (terminal act0_2 act1_2 act1_2 signs_band4_1_0)

private theorem signs_band4_2_0 :
    ∀ i j k r, 0 < scale t2_4 t1_2 t2_4 (tables0 i) j k r := by
  decide +kernel

theorem band4_2 : Covers band4 ⟨2,4⟩ ⟨1,2⟩ ⟨2,4⟩ :=
  one band4_ok
    (terminal act2_4 act1_2 act2_4 signs_band4_2_0)

private theorem signs_band4_3_0 :
    ∀ i j k r, 0 < scale t2_4 t1_2 t3_4 (tables0 i) j k r := by
  decide +kernel

theorem band4_3 : Covers band4 ⟨2,4⟩ ⟨1,2⟩ ⟨3,4⟩ :=
  one band4_ok
    (terminal act2_4 act1_2 act3_4 signs_band4_3_0)

private theorem signs_band4_4_0 :
    ∀ i j k r, 0 < scale t6_8 t2_4 t2_4 (tables0 i) j k r := by
  decide +kernel

theorem band4_4 : Covers band4 ⟨6,8⟩ ⟨2,4⟩ ⟨2,4⟩ :=
  one band4_ok
    (terminal act6_8 act2_4 act2_4 signs_band4_4_0)

private theorem signs_band4_5_0 :
    ∀ i j k r, 0 < scale t12_16 t7_8 t11_16 (tables0 i) j k r := by
  decide +kernel

theorem band4_5 : Covers band4 ⟨12,16⟩ ⟨7,8⟩ ⟨11,16⟩ :=
  one band4_ok
    (terminal act12_16 act7_8 act11_16 signs_band4_5_0)

end RA18.Fourth.Spin.Wave.T13
