module
public import RA18.SpinWaveMaps
public import RA18.SpinWaveT25
@[expose] public section
/-! Check every box using test 25. -/
noncomputable section
namespace RA18.Fourth.Spin.Wave.T25
open Box Map Blend
set_option maxHeartbeats 20000000
set_option maxRecDepth 26000

private theorem signs_band5_0_0 :
    ∀ i j k r, 0 < scale t12_16 t1_2 t4_8 (tables0 i) j k r := by
  decide +kernel

private theorem signs_band5_0_1 :
    ∀ i j k r, 0 < scale t12_16 t1_2 t4_8 (tables1 i) j k r := by
  decide +kernel

theorem band5_0 : Covers band5 ⟨12,16⟩ ⟨1,2⟩ ⟨4,8⟩ :=
  two band5_ok
    (terminal act12_16 act1_2 act4_8 signs_band5_0_0)
    (terminal act12_16 act1_2 act4_8 signs_band5_0_1)

private theorem signs_band5_1_0 :
    ∀ i j k r, 0 < scale t12_16 t15_16 t5_8 (tables0 i) j k r := by
  decide +kernel

private theorem signs_band5_1_1 :
    ∀ i j k r, 0 < scale t12_16 t15_16 t5_8 (tables1 i) j k r := by
  decide +kernel

theorem band5_1 : Covers band5 ⟨12,16⟩ ⟨15,16⟩ ⟨5,8⟩ :=
  two band5_ok
    (terminal act12_16 act15_16 act5_8 signs_band5_1_0)
    (terminal act12_16 act15_16 act5_8 signs_band5_1_1)

private theorem signs_band5_2_0 :
    ∀ i j k r, 0 < scale t52_64 t15_16 t20_32 (tables0 i) j k r := by
  decide +kernel

private theorem signs_band5_2_1 :
    ∀ i j k r, 0 < scale t52_64 t15_16 t20_32 (tables1 i) j k r := by
  decide +kernel

theorem band5_2 : Covers band5 ⟨52,64⟩ ⟨15,16⟩ ⟨20,32⟩ :=
  two band5_ok
    (terminal act52_64 act15_16 act20_32 signs_band5_2_0)
    (terminal act52_64 act15_16 act20_32 signs_band5_2_1)

private theorem signs_band5_3_0 :
    ∀ i j k r, 0 < scale t52_64 t15_16 t21_32 (tables0 i) j k r := by
  decide +kernel

private theorem signs_band5_3_1 :
    ∀ i j k r, 0 < scale t52_64 t15_16 t21_32 (tables1 i) j k r := by
  decide +kernel

theorem band5_3 : Covers band5 ⟨52,64⟩ ⟨15,16⟩ ⟨21,32⟩ :=
  two band5_ok
    (terminal act52_64 act15_16 act21_32 signs_band5_3_0)
    (terminal act52_64 act15_16 act21_32 signs_band5_3_1)

private theorem signs_band5_4_0 :
    ∀ i j k r, 0 < scale t212_256 t61_64 t10_16 (tables0 i) j k r := by
  decide +kernel

private theorem signs_band5_4_1 :
    ∀ i j k r, 0 < scale t212_256 t61_64 t10_16 (tables1 i) j k r := by
  decide +kernel

theorem band5_4 : Covers band5 ⟨212,256⟩ ⟨61,64⟩ ⟨10,16⟩ :=
  two band5_ok
    (terminal act212_256 act61_64 act10_16 signs_band5_4_0)
    (terminal act212_256 act61_64 act10_16 signs_band5_4_1)

private theorem signs_band5_5_0 :
    ∀ i j k r, 0 < scale t106_128 t31_32 t10_16 (tables0 i) j k r := by
  decide +kernel

private theorem signs_band5_5_1 :
    ∀ i j k r, 0 < scale t106_128 t31_32 t10_16 (tables1 i) j k r := by
  decide +kernel

theorem band5_5 : Covers band5 ⟨106,128⟩ ⟨31,32⟩ ⟨10,16⟩ :=
  two band5_ok
    (terminal act106_128 act31_32 act10_16 signs_band5_5_0)
    (terminal act106_128 act31_32 act10_16 signs_band5_5_1)

private theorem signs_band5_6_0 :
    ∀ i j k r, 0 < scale t26_32 t31_32 t11_16 (tables0 i) j k r := by
  decide +kernel

private theorem signs_band5_6_1 :
    ∀ i j k r, 0 < scale t26_32 t31_32 t11_16 (tables1 i) j k r := by
  decide +kernel

theorem band5_6 : Covers band5 ⟨26,32⟩ ⟨31,32⟩ ⟨11,16⟩ :=
  two band5_ok
    (terminal act26_32 act31_32 act11_16 signs_band5_6_0)
    (terminal act26_32 act31_32 act11_16 signs_band5_6_1)

end RA18.Fourth.Spin.Wave.T25
