module
public import RA18.SpinWaveMaps
public import RA18.SpinWaveT22
@[expose] public section
/-! Check every box using test 22. -/
noncomputable section
namespace RA18.Fourth.Spin.Wave.T22
open Box Map Blend
set_option maxHeartbeats 20000000
set_option maxRecDepth 26000

private theorem signs_band5_0_0 :
    ∀ i j k r, 0 < scale t0_1 t0_1 t0_2 (tables0 i) j k r := by
  decide +kernel

private theorem signs_band5_0_1 :
    ∀ i j k r, 0 < scale t0_1 t0_1 t0_2 (tables1 i) j k r := by
  decide +kernel

theorem band5_0 : Covers band5 ⟨0,1⟩ ⟨0,1⟩ ⟨0,2⟩ :=
  two band5_ok
    (terminal act0_1 act0_1 act0_2 signs_band5_0_0)
    (terminal act0_1 act0_1 act0_2 signs_band5_0_1)

private theorem signs_band5_1_0 :
    ∀ i j k r, 0 < scale t13_16 t1_2 t4_8 (tables0 i) j k r := by
  decide +kernel

private theorem signs_band5_1_1 :
    ∀ i j k r, 0 < scale t13_16 t1_2 t4_8 (tables1 i) j k r := by
  decide +kernel

theorem band5_1 : Covers band5 ⟨13,16⟩ ⟨1,2⟩ ⟨4,8⟩ :=
  two band5_ok
    (terminal act13_16 act1_2 act4_8 signs_band5_1_0)
    (terminal act13_16 act1_2 act4_8 signs_band5_1_1)

private theorem signs_band5_2_0 :
    ∀ i j k r, 0 < scale t105_128 t29_32 t20_32 (tables0 i) j k r := by
  decide +kernel

private theorem signs_band5_2_1 :
    ∀ i j k r, 0 < scale t105_128 t29_32 t20_32 (tables1 i) j k r := by
  decide +kernel

theorem band5_2 : Covers band5 ⟨105,128⟩ ⟨29,32⟩ ⟨20,32⟩ :=
  two band5_ok
    (terminal act105_128 act29_32 act20_32 signs_band5_2_0)
    (terminal act105_128 act29_32 act20_32 signs_band5_2_1)

private theorem signs_band5_3_0 :
    ∀ i j k r, 0 < scale t213_256 t61_64 t10_16 (tables0 i) j k r := by
  decide +kernel

private theorem signs_band5_3_1 :
    ∀ i j k r, 0 < scale t213_256 t61_64 t10_16 (tables1 i) j k r := by
  decide +kernel

theorem band5_3 : Covers band5 ⟨213,256⟩ ⟨61,64⟩ ⟨10,16⟩ :=
  two band5_ok
    (terminal act213_256 act61_64 act10_16 signs_band5_3_0)
    (terminal act213_256 act61_64 act10_16 signs_band5_3_1)

private theorem signs_band5_4_0 :
    ∀ i j k r, 0 < scale t107_128 t15_16 t10_16 (tables0 i) j k r := by
  decide +kernel

private theorem signs_band5_4_1 :
    ∀ i j k r, 0 < scale t107_128 t15_16 t10_16 (tables1 i) j k r := by
  decide +kernel

theorem band5_4 : Covers band5 ⟨107,128⟩ ⟨15,16⟩ ⟨10,16⟩ :=
  two band5_ok
    (terminal act107_128 act15_16 act10_16 signs_band5_4_0)
    (terminal act107_128 act15_16 act10_16 signs_band5_4_1)

private theorem signs_band5_5_0 :
    ∀ i j k r, 0 < scale t27_32 t15_16 t10_16 (tables0 i) j k r := by
  decide +kernel

private theorem signs_band5_5_1 :
    ∀ i j k r, 0 < scale t27_32 t15_16 t10_16 (tables1 i) j k r := by
  decide +kernel

theorem band5_5 : Covers band5 ⟨27,32⟩ ⟨15,16⟩ ⟨10,16⟩ :=
  two band5_ok
    (terminal act27_32 act15_16 act10_16 signs_band5_5_0)
    (terminal act27_32 act15_16 act10_16 signs_band5_5_1)

private theorem signs_band5_6_0 :
    ∀ i j k r, 0 < scale t7_8 t1_2 t4_8 (tables0 i) j k r := by
  decide +kernel

private theorem signs_band5_6_1 :
    ∀ i j k r, 0 < scale t7_8 t1_2 t4_8 (tables1 i) j k r := by
  decide +kernel

theorem band5_6 : Covers band5 ⟨7,8⟩ ⟨1,2⟩ ⟨4,8⟩ :=
  two band5_ok
    (terminal act7_8 act1_2 act4_8 signs_band5_6_0)
    (terminal act7_8 act1_2 act4_8 signs_band5_6_1)

private theorem signs_band5_7_0 :
    ∀ i j k r, 0 < scale t15_16 t1_2 t5_8 (tables0 i) j k r := by
  decide +kernel

private theorem signs_band5_7_1 :
    ∀ i j k r, 0 < scale t15_16 t1_2 t5_8 (tables1 i) j k r := by
  decide +kernel

theorem band5_7 : Covers band5 ⟨15,16⟩ ⟨1,2⟩ ⟨5,8⟩ :=
  two band5_ok
    (terminal act15_16 act1_2 act5_8 signs_band5_7_0)
    (terminal act15_16 act1_2 act5_8 signs_band5_7_1)

end RA18.Fourth.Spin.Wave.T22
