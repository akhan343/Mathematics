module
public import RA18.SpinBlendMaps
public import RA18.SpinBlendT5
@[expose] public section
/-! Check every box using test 5. -/
noncomputable section
namespace RA18.Fourth.Spin.Blend.T5
open Box Map
set_option maxHeartbeats 20000000
set_option maxRecDepth 26000

private theorem signs_loTest_0_0 :
    ∀ i j k r, 0 < scale t56_64 t30_32 t4_8 (tables0 i) j k r := by
  decide +kernel

private theorem signs_loTest_0_1 :
    ∀ i j k r, 0 < scale t56_64 t30_32 t4_8 (tables1 i) j k r := by
  decide +kernel

theorem loTest_0 : Covers (Cube loTest) ⟨56,64⟩ ⟨30,32⟩ ⟨4,8⟩ :=
  two loTest_ok
    (terminal act56_64 act30_32 act4_8 signs_loTest_0_0)
    (terminal act56_64 act30_32 act4_8 signs_loTest_0_1)

private theorem signs_loTest_1_0 :
    ∀ i j k r, 0 < scale t56_64 t31_32 t8_16 (tables0 i) j k r := by
  decide +kernel

private theorem signs_loTest_1_1 :
    ∀ i j k r, 0 < scale t56_64 t31_32 t8_16 (tables1 i) j k r := by
  decide +kernel

theorem loTest_1 : Covers (Cube loTest) ⟨56,64⟩ ⟨31,32⟩ ⟨8,16⟩ :=
  two loTest_ok
    (terminal act56_64 act31_32 act8_16 signs_loTest_1_0)
    (terminal act56_64 act31_32 act8_16 signs_loTest_1_1)

private theorem signs_loTest_2_0 :
    ∀ i j k r, 0 < scale t56_64 t31_32 t18_32 (tables0 i) j k r := by
  decide +kernel

private theorem signs_loTest_2_1 :
    ∀ i j k r, 0 < scale t56_64 t31_32 t18_32 (tables1 i) j k r := by
  decide +kernel

theorem loTest_2 : Covers (Cube loTest) ⟨56,64⟩ ⟨31,32⟩ ⟨18,32⟩ :=
  two loTest_ok
    (terminal act56_64 act31_32 act18_32 signs_loTest_2_0)
    (terminal act56_64 act31_32 act18_32 signs_loTest_2_1)

private theorem signs_loTest_3_0 :
    ∀ i j k r, 0 < scale t56_64 t62_64 t19_32 (tables0 i) j k r := by
  decide +kernel

private theorem signs_loTest_3_1 :
    ∀ i j k r, 0 < scale t56_64 t62_64 t19_32 (tables1 i) j k r := by
  decide +kernel

theorem loTest_3 : Covers (Cube loTest) ⟨56,64⟩ ⟨62,64⟩ ⟨19,32⟩ :=
  two loTest_ok
    (terminal act56_64 act62_64 act19_32 signs_loTest_3_0)
    (terminal act56_64 act62_64 act19_32 signs_loTest_3_1)

private theorem signs_loTest_4_0 :
    ∀ i j k r, 0 < scale t113_128 t63_64 t19_32 (tables0 i) j k r := by
  decide +kernel

private theorem signs_loTest_4_1 :
    ∀ i j k r, 0 < scale t113_128 t63_64 t19_32 (tables1 i) j k r := by
  decide +kernel

theorem loTest_4 : Covers (Cube loTest) ⟨113,128⟩ ⟨63,64⟩ ⟨19,32⟩ :=
  two loTest_ok
    (terminal act113_128 act63_64 act19_32 signs_loTest_4_0)
    (terminal act113_128 act63_64 act19_32 signs_loTest_4_1)

private theorem signs_loTest_5_0 :
    ∀ i j k r, 0 < scale t57_64 t14_16 t9_16 (tables0 i) j k r := by
  decide +kernel

private theorem signs_loTest_5_1 :
    ∀ i j k r, 0 < scale t57_64 t14_16 t9_16 (tables1 i) j k r := by
  decide +kernel

theorem loTest_5 : Covers (Cube loTest) ⟨57,64⟩ ⟨14,16⟩ ⟨9,16⟩ :=
  two loTest_ok
    (terminal act57_64 act14_16 act9_16 signs_loTest_5_0)
    (terminal act57_64 act14_16 act9_16 signs_loTest_5_1)

private theorem signs_loTest_6_0 :
    ∀ i j k r, 0 < scale t228_256 t63_64 t9_16 (tables0 i) j k r := by
  decide +kernel

private theorem signs_loTest_6_1 :
    ∀ i j k r, 0 < scale t228_256 t63_64 t9_16 (tables1 i) j k r := by
  decide +kernel

theorem loTest_6 : Covers (Cube loTest) ⟨228,256⟩ ⟨63,64⟩ ⟨9,16⟩ :=
  two loTest_ok
    (terminal act228_256 act63_64 act9_16 signs_loTest_6_0)
    (terminal act228_256 act63_64 act9_16 signs_loTest_6_1)

private theorem signs_loTest_7_0 :
    ∀ i j k r, 0 < scale t58_64 t6_8 t4_8 (tables0 i) j k r := by
  decide +kernel

private theorem signs_loTest_7_1 :
    ∀ i j k r, 0 < scale t58_64 t6_8 t4_8 (tables1 i) j k r := by
  decide +kernel

theorem loTest_7 : Covers (Cube loTest) ⟨58,64⟩ ⟨6,8⟩ ⟨4,8⟩ :=
  two loTest_ok
    (terminal act58_64 act6_8 act4_8 signs_loTest_7_0)
    (terminal act58_64 act6_8 act4_8 signs_loTest_7_1)

private theorem signs_loTest_8_0 :
    ∀ i j k r, 0 < scale t28_32 t14_16 t5_8 (tables0 i) j k r := by
  decide +kernel

private theorem signs_loTest_8_1 :
    ∀ i j k r, 0 < scale t28_32 t14_16 t5_8 (tables1 i) j k r := by
  decide +kernel

theorem loTest_8 : Covers (Cube loTest) ⟨28,32⟩ ⟨14,16⟩ ⟨5,8⟩ :=
  two loTest_ok
    (terminal act28_32 act14_16 act5_8 signs_loTest_8_0)
    (terminal act28_32 act14_16 act5_8 signs_loTest_8_1)

private theorem signs_loTest_9_0 :
    ∀ i j k r, 0 < scale t56_64 t30_32 t10_16 (tables0 i) j k r := by
  decide +kernel

private theorem signs_loTest_9_1 :
    ∀ i j k r, 0 < scale t56_64 t30_32 t10_16 (tables1 i) j k r := by
  decide +kernel

theorem loTest_9 : Covers (Cube loTest) ⟨56,64⟩ ⟨30,32⟩ ⟨10,16⟩ :=
  two loTest_ok
    (terminal act56_64 act30_32 act10_16 signs_loTest_9_0)
    (terminal act56_64 act30_32 act10_16 signs_loTest_9_1)

private theorem signs_loTest_10_0 :
    ∀ i j k r, 0 < scale t114_128 t30_32 t10_16 (tables0 i) j k r := by
  decide +kernel

private theorem signs_loTest_10_1 :
    ∀ i j k r, 0 < scale t114_128 t30_32 t10_16 (tables1 i) j k r := by
  decide +kernel

theorem loTest_10 : Covers (Cube loTest) ⟨114,128⟩ ⟨30,32⟩ ⟨10,16⟩ :=
  two loTest_ok
    (terminal act114_128 act30_32 act10_16 signs_loTest_10_0)
    (terminal act114_128 act30_32 act10_16 signs_loTest_10_1)

private theorem signs_loTest_11_0 :
    ∀ i j k r, 0 < scale t113_128 t62_64 t10_16 (tables0 i) j k r := by
  decide +kernel

private theorem signs_loTest_11_1 :
    ∀ i j k r, 0 < scale t113_128 t62_64 t10_16 (tables1 i) j k r := by
  decide +kernel

theorem loTest_11 : Covers (Cube loTest) ⟨113,128⟩ ⟨62,64⟩ ⟨10,16⟩ :=
  two loTest_ok
    (terminal act113_128 act62_64 act10_16 signs_loTest_11_0)
    (terminal act113_128 act62_64 act10_16 signs_loTest_11_1)

private theorem signs_loTest_12_0 :
    ∀ i j k r, 0 < scale t113_128 t63_64 t10_16 (tables0 i) j k r := by
  decide +kernel

private theorem signs_loTest_12_1 :
    ∀ i j k r, 0 < scale t113_128 t63_64 t10_16 (tables1 i) j k r := by
  decide +kernel

theorem loTest_12 : Covers (Cube loTest) ⟨113,128⟩ ⟨63,64⟩ ⟨10,16⟩ :=
  two loTest_ok
    (terminal act113_128 act63_64 act10_16 signs_loTest_12_0)
    (terminal act113_128 act63_64 act10_16 signs_loTest_12_1)

private theorem signs_loTest_13_0 :
    ∀ i j k r, 0 < scale t114_128 t62_64 t10_16 (tables0 i) j k r := by
  decide +kernel

private theorem signs_loTest_13_1 :
    ∀ i j k r, 0 < scale t114_128 t62_64 t10_16 (tables1 i) j k r := by
  decide +kernel

theorem loTest_13 : Covers (Cube loTest) ⟨114,128⟩ ⟨62,64⟩ ⟨10,16⟩ :=
  two loTest_ok
    (terminal act114_128 act62_64 act10_16 signs_loTest_13_0)
    (terminal act114_128 act62_64 act10_16 signs_loTest_13_1)

private theorem signs_loTest_14_0 :
    ∀ i j k r, 0 < scale t114_128 t63_64 t10_16 (tables0 i) j k r := by
  decide +kernel

private theorem signs_loTest_14_1 :
    ∀ i j k r, 0 < scale t114_128 t63_64 t10_16 (tables1 i) j k r := by
  decide +kernel

theorem loTest_14 : Covers (Cube loTest) ⟨114,128⟩ ⟨63,64⟩ ⟨10,16⟩ :=
  two loTest_ok
    (terminal act114_128 act63_64 act10_16 signs_loTest_14_0)
    (terminal act114_128 act63_64 act10_16 signs_loTest_14_1)

private theorem signs_loTest_15_0 :
    ∀ i j k r, 0 < scale t29_32 t6_8 t5_8 (tables0 i) j k r := by
  decide +kernel

private theorem signs_loTest_15_1 :
    ∀ i j k r, 0 < scale t29_32 t6_8 t5_8 (tables1 i) j k r := by
  decide +kernel

theorem loTest_15 : Covers (Cube loTest) ⟨29,32⟩ ⟨6,8⟩ ⟨5,8⟩ :=
  two loTest_ok
    (terminal act29_32 act6_8 act5_8 signs_loTest_15_0)
    (terminal act29_32 act6_8 act5_8 signs_loTest_15_1)

end RA18.Fourth.Spin.Blend.T5
