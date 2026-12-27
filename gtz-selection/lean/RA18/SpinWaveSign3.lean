module
public import RA18.SpinWaveMaps
public import RA18.SpinWaveT3
@[expose] public section
/-! Check every box using test 3. -/
noncomputable section
namespace RA18.Fourth.Spin.Wave.T3
open Box Map Blend
set_option maxHeartbeats 20000000
set_option maxRecDepth 26000

private theorem signs_band1_0_0 :
    ∀ i j k r, 0 < scale t0_1 t0_1 t0_2 (tables0 i) j k r := by
  decide +kernel

private theorem signs_band1_0_1 :
    ∀ i j k r, 0 < scale t0_1 t0_1 t0_2 (tables1 i) j k r := by
  decide +kernel

theorem band1_0 : Covers band1 ⟨0,1⟩ ⟨0,1⟩ ⟨0,2⟩ :=
  two band1_ok
    (terminal act0_1 act0_1 act0_2 signs_band1_0_0)
    (terminal act0_1 act0_1 act0_2 signs_band1_0_1)

private theorem signs_band1_1_0 :
    ∀ i j k r, 0 < scale t6_8 t6_8 t2_4 (tables0 i) j k r := by
  decide +kernel

private theorem signs_band1_1_1 :
    ∀ i j k r, 0 < scale t6_8 t6_8 t2_4 (tables1 i) j k r := by
  decide +kernel

theorem band1_1 : Covers band1 ⟨6,8⟩ ⟨6,8⟩ ⟨2,4⟩ :=
  two band1_ok
    (terminal act6_8 act6_8 act2_4 signs_band1_1_0)
    (terminal act6_8 act6_8 act2_4 signs_band1_1_1)

private theorem signs_band1_2_0 :
    ∀ i j k r, 0 < scale t6_8 t7_8 t4_8 (tables0 i) j k r := by
  decide +kernel

private theorem signs_band1_2_1 :
    ∀ i j k r, 0 < scale t6_8 t7_8 t4_8 (tables1 i) j k r := by
  decide +kernel

theorem band1_2 : Covers band1 ⟨6,8⟩ ⟨7,8⟩ ⟨4,8⟩ :=
  two band1_ok
    (terminal act6_8 act7_8 act4_8 signs_band1_2_0)
    (terminal act6_8 act7_8 act4_8 signs_band1_2_1)

private theorem signs_band1_3_0 :
    ∀ i j k r, 0 < scale t6_8 t7_8 t5_8 (tables0 i) j k r := by
  decide +kernel

private theorem signs_band1_3_1 :
    ∀ i j k r, 0 < scale t6_8 t7_8 t5_8 (tables1 i) j k r := by
  decide +kernel

theorem band1_3 : Covers band1 ⟨6,8⟩ ⟨7,8⟩ ⟨5,8⟩ :=
  two band1_ok
    (terminal act6_8 act7_8 act5_8 signs_band1_3_0)
    (terminal act6_8 act7_8 act5_8 signs_band1_3_1)

private theorem signs_band1_4_0 :
    ∀ i j k r, 0 < scale t7_8 t1_2 t4_8 (tables0 i) j k r := by
  decide +kernel

private theorem signs_band1_4_1 :
    ∀ i j k r, 0 < scale t7_8 t1_2 t4_8 (tables1 i) j k r := by
  decide +kernel

theorem band1_4 : Covers band1 ⟨7,8⟩ ⟨1,2⟩ ⟨4,8⟩ :=
  two band1_ok
    (terminal act7_8 act1_2 act4_8 signs_band1_4_0)
    (terminal act7_8 act1_2 act4_8 signs_band1_4_1)

private theorem signs_band1_5_0 :
    ∀ i j k r, 0 < scale t7_8 t1_2 t5_8 (tables0 i) j k r := by
  decide +kernel

private theorem signs_band1_5_1 :
    ∀ i j k r, 0 < scale t7_8 t1_2 t5_8 (tables1 i) j k r := by
  decide +kernel

theorem band1_5 : Covers band1 ⟨7,8⟩ ⟨1,2⟩ ⟨5,8⟩ :=
  two band1_ok
    (terminal act7_8 act1_2 act5_8 signs_band1_5_0)
    (terminal act7_8 act1_2 act5_8 signs_band1_5_1)

end RA18.Fourth.Spin.Wave.T3
