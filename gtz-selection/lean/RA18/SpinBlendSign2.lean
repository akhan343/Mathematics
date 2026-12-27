module
public import RA18.SpinBlendMaps
public import RA18.SpinBlendT2
@[expose] public section
/-! Check every box using test 2. -/
noncomputable section
namespace RA18.Fourth.Spin.Blend.T2
open Box Map
set_option maxHeartbeats 20000000
set_option maxRecDepth 26000

private theorem signs_loTest_0_0 :
    ∀ i j k r, 0 < scale t0_2 t0_1 t0_1 (tables0 i) j k r := by
  decide +kernel

theorem loTest_0 : Covers (Cube loTest) ⟨0,2⟩ ⟨0,1⟩ ⟨0,1⟩ :=
  one loTest_ok
    (terminal act0_2 act0_1 act0_1 signs_loTest_0_0)

private theorem signs_loTest_1_0 :
    ∀ i j k r, 0 < scale t6_8 t6_8 t4_8 (tables0 i) j k r := by
  decide +kernel

theorem loTest_1 : Covers (Cube loTest) ⟨6,8⟩ ⟨6,8⟩ ⟨4,8⟩ :=
  one loTest_ok
    (terminal act6_8 act6_8 act4_8 signs_loTest_1_0)

private theorem signs_loTest_2_0 :
    ∀ i j k r, 0 < scale t12_16 t15_16 t9_16 (tables0 i) j k r := by
  decide +kernel

theorem loTest_2 : Covers (Cube loTest) ⟨12,16⟩ ⟨15,16⟩ ⟨9,16⟩ :=
  one loTest_ok
    (terminal act12_16 act15_16 act9_16 signs_loTest_2_0)

private theorem signs_loTest_3_0 :
    ∀ i j k r, 0 < scale t26_32 t62_64 t9_16 (tables0 i) j k r := by
  decide +kernel

theorem loTest_3 : Covers (Cube loTest) ⟨26,32⟩ ⟨62,64⟩ ⟨9,16⟩ :=
  one loTest_ok
    (terminal act26_32 act62_64 act9_16 signs_loTest_3_0)

private theorem signs_loTest_4_0 :
    ∀ i j k r, 0 < scale t6_8 t6_8 t5_8 (tables0 i) j k r := by
  decide +kernel

theorem loTest_4 : Covers (Cube loTest) ⟨6,8⟩ ⟨6,8⟩ ⟨5,8⟩ :=
  one loTest_ok
    (terminal act6_8 act6_8 act5_8 signs_loTest_4_0)

private theorem signs_loTest_5_0 :
    ∀ i j k r, 0 < scale t12_16 t7_8 t5_8 (tables0 i) j k r := by
  decide +kernel

theorem loTest_5 : Covers (Cube loTest) ⟨12,16⟩ ⟨7,8⟩ ⟨5,8⟩ :=
  one loTest_ok
    (terminal act12_16 act7_8 act5_8 signs_loTest_5_0)

private theorem signs_loTest_6_0 :
    ∀ i j k r, 0 < scale t26_32 t62_64 t5_8 (tables0 i) j k r := by
  decide +kernel

theorem loTest_6 : Covers (Cube loTest) ⟨26,32⟩ ⟨62,64⟩ ⟨5,8⟩ :=
  one loTest_ok
    (terminal act26_32 act62_64 act5_8 signs_loTest_6_0)

private theorem signs_loTest_7_0 :
    ∀ i j k r, 0 < scale t27_32 t62_64 t11_16 (tables0 i) j k r := by
  decide +kernel

theorem loTest_7 : Covers (Cube loTest) ⟨27,32⟩ ⟨62,64⟩ ⟨11,16⟩ :=
  one loTest_ok
    (terminal act27_32 act62_64 act11_16 signs_loTest_7_0)

private theorem signs_loTest_8_0 :
    ∀ i j k r, 0 < scale t26_32 t126_128 t5_8 (tables0 i) j k r := by
  decide +kernel

theorem loTest_8 : Covers (Cube loTest) ⟨26,32⟩ ⟨126,128⟩ ⟨5,8⟩ :=
  one loTest_ok
    (terminal act26_32 act126_128 act5_8 signs_loTest_8_0)

private theorem signs_loTest_9_0 :
    ∀ i j k r, 0 < scale t57_64 t2_4 t4_8 (tables0 i) j k r := by
  decide +kernel

theorem loTest_9 : Covers (Cube loTest) ⟨57,64⟩ ⟨2,4⟩ ⟨4,8⟩ :=
  one loTest_ok
    (terminal act57_64 act2_4 act4_8 signs_loTest_9_0)

private theorem signs_loTest_10_0 :
    ∀ i j k r, 0 < scale t3_4 t1_2 t3_4 (tables0 i) j k r := by
  decide +kernel

theorem loTest_10 : Covers (Cube loTest) ⟨3,4⟩ ⟨1,2⟩ ⟨3,4⟩ :=
  one loTest_ok
    (terminal act3_4 act1_2 act3_4 signs_loTest_10_0)

end RA18.Fourth.Spin.Blend.T2
