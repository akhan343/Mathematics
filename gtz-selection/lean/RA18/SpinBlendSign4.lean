module
public import RA18.SpinBlendMaps
public import RA18.SpinBlendT4
@[expose] public section
/-! Check every box using test 4. -/
noncomputable section
namespace RA18.Fourth.Spin.Blend.T4
open Box Map
set_option maxHeartbeats 20000000
set_option maxRecDepth 26000

private theorem signs_loTest_0_0 :
    ∀ i j k r, 0 < scale t6_8 t15_16 t8_16 (tables0 i) j k r := by
  decide +kernel

private theorem signs_loTest_0_1 :
    ∀ i j k r, 0 < scale t6_8 t15_16 t8_16 (tables1 i) j k r := by
  decide +kernel

theorem loTest_0 : Covers (Cube loTest) ⟨6,8⟩ ⟨15,16⟩ ⟨8,16⟩ :=
  two loTest_ok
    (terminal act6_8 act15_16 act8_16 signs_loTest_0_0)
    (terminal act6_8 act15_16 act8_16 signs_loTest_0_1)

private theorem signs_loTest_1_0 :
    ∀ i j k r, 0 < scale t55_64 t62_64 t9_16 (tables0 i) j k r := by
  decide +kernel

private theorem signs_loTest_1_1 :
    ∀ i j k r, 0 < scale t55_64 t62_64 t9_16 (tables1 i) j k r := by
  decide +kernel

theorem loTest_1 : Covers (Cube loTest) ⟨55,64⟩ ⟨62,64⟩ ⟨9,16⟩ :=
  two loTest_ok
    (terminal act55_64 act62_64 act9_16 signs_loTest_1_0)
    (terminal act55_64 act62_64 act9_16 signs_loTest_1_1)

private theorem signs_loTest_2_0 :
    ∀ i j k r, 0 < scale t111_128 t126_128 t9_16 (tables0 i) j k r := by
  decide +kernel

private theorem signs_loTest_2_1 :
    ∀ i j k r, 0 < scale t111_128 t126_128 t9_16 (tables1 i) j k r := by
  decide +kernel

theorem loTest_2 : Covers (Cube loTest) ⟨111,128⟩ ⟨126,128⟩ ⟨9,16⟩ :=
  two loTest_ok
    (terminal act111_128 act126_128 act9_16 signs_loTest_2_0)
    (terminal act111_128 act126_128 act9_16 signs_loTest_2_1)

private theorem signs_loTest_3_0 :
    ∀ i j k r, 0 < scale t111_128 t127_128 t9_16 (tables0 i) j k r := by
  decide +kernel

private theorem signs_loTest_3_1 :
    ∀ i j k r, 0 < scale t111_128 t127_128 t9_16 (tables1 i) j k r := by
  decide +kernel

theorem loTest_3 : Covers (Cube loTest) ⟨111,128⟩ ⟨127,128⟩ ⟨9,16⟩ :=
  two loTest_ok
    (terminal act111_128 act127_128 act9_16 signs_loTest_3_0)
    (terminal act111_128 act127_128 act9_16 signs_loTest_3_1)

private theorem signs_loTest_4_0 :
    ∀ i j k r, 0 < scale t111_128 t62_64 t10_16 (tables0 i) j k r := by
  decide +kernel

private theorem signs_loTest_4_1 :
    ∀ i j k r, 0 < scale t111_128 t62_64 t10_16 (tables1 i) j k r := by
  decide +kernel

theorem loTest_4 : Covers (Cube loTest) ⟨111,128⟩ ⟨62,64⟩ ⟨10,16⟩ :=
  two loTest_ok
    (terminal act111_128 act62_64 act10_16 signs_loTest_4_0)
    (terminal act111_128 act62_64 act10_16 signs_loTest_4_1)

private theorem signs_loTest_5_0 :
    ∀ i j k r, 0 < scale t223_256 t126_128 t5_8 (tables0 i) j k r := by
  decide +kernel

private theorem signs_loTest_5_1 :
    ∀ i j k r, 0 < scale t223_256 t126_128 t5_8 (tables1 i) j k r := by
  decide +kernel

theorem loTest_5 : Covers (Cube loTest) ⟨223,256⟩ ⟨126,128⟩ ⟨5,8⟩ :=
  two loTest_ok
    (terminal act223_256 act126_128 act5_8 signs_loTest_5_0)
    (terminal act223_256 act126_128 act5_8 signs_loTest_5_1)

private theorem signs_loTest_6_0 :
    ∀ i j k r, 0 < scale t56_64 t14_16 t4_8 (tables0 i) j k r := by
  decide +kernel

private theorem signs_loTest_6_1 :
    ∀ i j k r, 0 < scale t56_64 t14_16 t4_8 (tables1 i) j k r := by
  decide +kernel

theorem loTest_6 : Covers (Cube loTest) ⟨56,64⟩ ⟨14,16⟩ ⟨4,8⟩ :=
  two loTest_ok
    (terminal act56_64 act14_16 act4_8 signs_loTest_6_0)
    (terminal act56_64 act14_16 act4_8 signs_loTest_6_1)

private theorem signs_loTest_7_0 :
    ∀ i j k r, 0 < scale t112_128 t63_64 t19_32 (tables0 i) j k r := by
  decide +kernel

private theorem signs_loTest_7_1 :
    ∀ i j k r, 0 < scale t112_128 t63_64 t19_32 (tables1 i) j k r := by
  decide +kernel

theorem loTest_7 : Covers (Cube loTest) ⟨112,128⟩ ⟨63,64⟩ ⟨19,32⟩ :=
  two loTest_ok
    (terminal act112_128 act63_64 act19_32 signs_loTest_7_0)
    (terminal act112_128 act63_64 act19_32 signs_loTest_7_1)

private theorem signs_loTest_8_0 :
    ∀ i j k r, 0 < scale t112_128 t62_64 t10_16 (tables0 i) j k r := by
  decide +kernel

private theorem signs_loTest_8_1 :
    ∀ i j k r, 0 < scale t112_128 t62_64 t10_16 (tables1 i) j k r := by
  decide +kernel

theorem loTest_8 : Covers (Cube loTest) ⟨112,128⟩ ⟨62,64⟩ ⟨10,16⟩ :=
  two loTest_ok
    (terminal act112_128 act62_64 act10_16 signs_loTest_8_0)
    (terminal act112_128 act62_64 act10_16 signs_loTest_8_1)

private theorem signs_loTest_9_0 :
    ∀ i j k r, 0 < scale t112_128 t63_64 t10_16 (tables0 i) j k r := by
  decide +kernel

private theorem signs_loTest_9_1 :
    ∀ i j k r, 0 < scale t112_128 t63_64 t10_16 (tables1 i) j k r := by
  decide +kernel

theorem loTest_9 : Covers (Cube loTest) ⟨112,128⟩ ⟨63,64⟩ ⟨10,16⟩ :=
  two loTest_ok
    (terminal act112_128 act63_64 act10_16 signs_loTest_9_0)
    (terminal act112_128 act63_64 act10_16 signs_loTest_9_1)

private theorem signs_loTest_10_0 :
    ∀ i j k r, 0 < scale t57_64 t15_16 t11_16 (tables0 i) j k r := by
  decide +kernel

private theorem signs_loTest_10_1 :
    ∀ i j k r, 0 < scale t57_64 t15_16 t11_16 (tables1 i) j k r := by
  decide +kernel

theorem loTest_10 : Covers (Cube loTest) ⟨57,64⟩ ⟨15,16⟩ ⟨11,16⟩ :=
  two loTest_ok
    (terminal act57_64 act15_16 act11_16 signs_loTest_10_0)
    (terminal act57_64 act15_16 act11_16 signs_loTest_10_1)

end RA18.Fourth.Spin.Blend.T4
