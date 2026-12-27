module
public import RA18.SpinWaveMaps
public import RA18.SpinWaveT17
@[expose] public section
/-! Check every box using test 17. -/
noncomputable section
namespace RA18.Fourth.Spin.Wave.T17
open Box Map Blend
set_option maxHeartbeats 20000000
set_option maxRecDepth 26000

private theorem signs_band4_0_0 :
    ∀ i j k r, 0 < scale t1_2 t0_1 t0_2 (tables0 i) j k r := by
  decide +kernel

private theorem signs_band4_0_1 :
    ∀ i j k r, 0 < scale t1_2 t0_1 t0_2 (tables1 i) j k r := by
  decide +kernel

theorem band4_0 : Covers band4 ⟨1,2⟩ ⟨0,1⟩ ⟨0,2⟩ :=
  two band4_ok
    (terminal act1_2 act0_1 act0_2 signs_band4_0_0)
    (terminal act1_2 act0_1 act0_2 signs_band4_0_1)

private theorem signs_band4_1_0 :
    ∀ i j k r, 0 < scale t7_8 t2_4 t2_4 (tables0 i) j k r := by
  decide +kernel

private theorem signs_band4_1_1 :
    ∀ i j k r, 0 < scale t7_8 t2_4 t2_4 (tables1 i) j k r := by
  decide +kernel

theorem band4_1 : Covers band4 ⟨7,8⟩ ⟨2,4⟩ ⟨2,4⟩ :=
  two band4_ok
    (terminal act7_8 act2_4 act2_4 signs_band4_1_0)
    (terminal act7_8 act2_4 act2_4 signs_band4_1_1)

private theorem signs_band4_2_0 :
    ∀ i j k r, 0 < scale t15_16 t3_4 t8_16 (tables0 i) j k r := by
  decide +kernel

private theorem signs_band4_2_1 :
    ∀ i j k r, 0 < scale t15_16 t3_4 t8_16 (tables1 i) j k r := by
  decide +kernel

theorem band4_2 : Covers band4 ⟨15,16⟩ ⟨3,4⟩ ⟨8,16⟩ :=
  two band4_ok
    (terminal act15_16 act3_4 act8_16 signs_band4_2_0)
    (terminal act15_16 act3_4 act8_16 signs_band4_2_1)

end RA18.Fourth.Spin.Wave.T17
