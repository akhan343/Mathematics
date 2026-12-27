module
public import RA18.SpinWaveMaps
public import RA18.SpinWaveT7
@[expose] public section
/-! Check every box using test 7. -/
noncomputable section
namespace RA18.Fourth.Spin.Wave.T7
open Box Map Blend
set_option maxHeartbeats 20000000
set_option maxRecDepth 26000

private theorem signs_band2_0_0 :
    ∀ i j k r, 0 < scale t7_8 t1_2 t8_16 (tables0 i) j k r := by
  decide +kernel

private theorem signs_band2_0_1 :
    ∀ i j k r, 0 < scale t7_8 t1_2 t8_16 (tables1 i) j k r := by
  decide +kernel

theorem band2_0 : Covers band2 ⟨7,8⟩ ⟨1,2⟩ ⟨8,16⟩ :=
  two band2_ok
    (terminal act7_8 act1_2 act8_16 signs_band2_0_0)
    (terminal act7_8 act1_2 act8_16 signs_band2_0_1)

private theorem signs_band2_1_0 :
    ∀ i j k r, 0 < scale t3_4 t2_4 t9_16 (tables0 i) j k r := by
  decide +kernel

private theorem signs_band2_1_1 :
    ∀ i j k r, 0 < scale t3_4 t2_4 t9_16 (tables1 i) j k r := by
  decide +kernel

theorem band2_1 : Covers band2 ⟨3,4⟩ ⟨2,4⟩ ⟨9,16⟩ :=
  two band2_ok
    (terminal act3_4 act2_4 act9_16 signs_band2_1_0)
    (terminal act3_4 act2_4 act9_16 signs_band2_1_1)

private theorem signs_band2_2_0 :
    ∀ i j k r, 0 < scale t15_16 t3_4 t9_16 (tables0 i) j k r := by
  decide +kernel

private theorem signs_band2_2_1 :
    ∀ i j k r, 0 < scale t15_16 t3_4 t9_16 (tables1 i) j k r := by
  decide +kernel

theorem band2_2 : Covers band2 ⟨15,16⟩ ⟨3,4⟩ ⟨9,16⟩ :=
  two band2_ok
    (terminal act15_16 act3_4 act9_16 signs_band2_2_0)
    (terminal act15_16 act3_4 act9_16 signs_band2_2_1)

end RA18.Fourth.Spin.Wave.T7
