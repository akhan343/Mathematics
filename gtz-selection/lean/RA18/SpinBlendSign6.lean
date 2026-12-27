module
public import RA18.SpinBlendMaps
public import RA18.SpinBlendT6
@[expose] public section
/-! Check every box using test 6. -/
noncomputable section
namespace RA18.Fourth.Spin.Blend.T6
open Box Map
set_option maxHeartbeats 20000000
set_option maxRecDepth 26000

private theorem signs_loTest_0_0 :
    ∀ i j k r, 0 < scale t57_64 t3_4 t8_16 (tables0 i) j k r := by
  decide +kernel

private theorem signs_loTest_0_1 :
    ∀ i j k r, 0 < scale t57_64 t3_4 t8_16 (tables1 i) j k r := by
  decide +kernel

theorem loTest_0 : Covers (Cube loTest) ⟨57,64⟩ ⟨3,4⟩ ⟨8,16⟩ :=
  two loTest_ok
    (terminal act57_64 act3_4 act8_16 signs_loTest_0_0)
    (terminal act57_64 act3_4 act8_16 signs_loTest_0_1)

private theorem signs_loTest_1_0 :
    ∀ i j k r, 0 < scale t57_64 t30_32 t9_16 (tables0 i) j k r := by
  decide +kernel

private theorem signs_loTest_1_1 :
    ∀ i j k r, 0 < scale t57_64 t30_32 t9_16 (tables1 i) j k r := by
  decide +kernel

theorem loTest_1 : Covers (Cube loTest) ⟨57,64⟩ ⟨30,32⟩ ⟨9,16⟩ :=
  two loTest_ok
    (terminal act57_64 act30_32 act9_16 signs_loTest_1_0)
    (terminal act57_64 act30_32 act9_16 signs_loTest_1_1)

private theorem signs_loTest_2_0 :
    ∀ i j k r, 0 < scale t57_64 t62_64 t9_16 (tables0 i) j k r := by
  decide +kernel

private theorem signs_loTest_2_1 :
    ∀ i j k r, 0 < scale t57_64 t62_64 t9_16 (tables1 i) j k r := by
  decide +kernel

theorem loTest_2 : Covers (Cube loTest) ⟨57,64⟩ ⟨62,64⟩ ⟨9,16⟩ :=
  two loTest_ok
    (terminal act57_64 act62_64 act9_16 signs_loTest_2_0)
    (terminal act57_64 act62_64 act9_16 signs_loTest_2_1)

private theorem signs_loTest_3_0 :
    ∀ i j k r, 0 < scale t229_256 t63_64 t9_16 (tables0 i) j k r := by
  decide +kernel

private theorem signs_loTest_3_1 :
    ∀ i j k r, 0 < scale t229_256 t63_64 t9_16 (tables1 i) j k r := by
  decide +kernel

theorem loTest_3 : Covers (Cube loTest) ⟨229,256⟩ ⟨63,64⟩ ⟨9,16⟩ :=
  two loTest_ok
    (terminal act229_256 act63_64 act9_16 signs_loTest_3_0)
    (terminal act229_256 act63_64 act9_16 signs_loTest_3_1)

private theorem signs_loTest_4_0 :
    ∀ i j k r, 0 < scale t115_128 t63_64 t9_16 (tables0 i) j k r := by
  decide +kernel

private theorem signs_loTest_4_1 :
    ∀ i j k r, 0 < scale t115_128 t63_64 t9_16 (tables1 i) j k r := by
  decide +kernel

theorem loTest_4 : Covers (Cube loTest) ⟨115,128⟩ ⟨63,64⟩ ⟨9,16⟩ :=
  two loTest_ok
    (terminal act115_128 act63_64 act9_16 signs_loTest_4_0)
    (terminal act115_128 act63_64 act9_16 signs_loTest_4_1)

private theorem signs_loTest_5_0 :
    ∀ i j k r, 0 < scale t58_64 t14_16 t9_16 (tables0 i) j k r := by
  decide +kernel

private theorem signs_loTest_5_1 :
    ∀ i j k r, 0 < scale t58_64 t14_16 t9_16 (tables1 i) j k r := by
  decide +kernel

theorem loTest_5 : Covers (Cube loTest) ⟨58,64⟩ ⟨14,16⟩ ⟨9,16⟩ :=
  two loTest_ok
    (terminal act58_64 act14_16 act9_16 signs_loTest_5_0)
    (terminal act58_64 act14_16 act9_16 signs_loTest_5_1)

private theorem signs_loTest_6_0 :
    ∀ i j k r, 0 < scale t232_256 t62_64 t9_16 (tables0 i) j k r := by
  decide +kernel

private theorem signs_loTest_6_1 :
    ∀ i j k r, 0 < scale t232_256 t62_64 t9_16 (tables1 i) j k r := by
  decide +kernel

theorem loTest_6 : Covers (Cube loTest) ⟨232,256⟩ ⟨62,64⟩ ⟨9,16⟩ :=
  two loTest_ok
    (terminal act232_256 act62_64 act9_16 signs_loTest_6_0)
    (terminal act232_256 act62_64 act9_16 signs_loTest_6_1)

private theorem signs_loTest_7_0 :
    ∀ i j k r, 0 < scale t232_256 t63_64 t9_16 (tables0 i) j k r := by
  decide +kernel

private theorem signs_loTest_7_1 :
    ∀ i j k r, 0 < scale t232_256 t63_64 t9_16 (tables1 i) j k r := by
  decide +kernel

theorem loTest_7 : Covers (Cube loTest) ⟨232,256⟩ ⟨63,64⟩ ⟨9,16⟩ :=
  two loTest_ok
    (terminal act232_256 act63_64 act9_16 signs_loTest_7_0)
    (terminal act232_256 act63_64 act9_16 signs_loTest_7_1)

private theorem signs_loTest_8_0 :
    ∀ i j k r, 0 < scale t115_128 t30_32 t10_16 (tables0 i) j k r := by
  decide +kernel

private theorem signs_loTest_8_1 :
    ∀ i j k r, 0 < scale t115_128 t30_32 t10_16 (tables1 i) j k r := by
  decide +kernel

theorem loTest_8 : Covers (Cube loTest) ⟨115,128⟩ ⟨30,32⟩ ⟨10,16⟩ :=
  two loTest_ok
    (terminal act115_128 act30_32 act10_16 signs_loTest_8_0)
    (terminal act115_128 act30_32 act10_16 signs_loTest_8_1)

private theorem signs_loTest_9_0 :
    ∀ i j k r, 0 < scale t115_128 t31_32 t10_16 (tables0 i) j k r := by
  decide +kernel

private theorem signs_loTest_9_1 :
    ∀ i j k r, 0 < scale t115_128 t31_32 t10_16 (tables1 i) j k r := by
  decide +kernel

theorem loTest_9 : Covers (Cube loTest) ⟨115,128⟩ ⟨31,32⟩ ⟨10,16⟩ :=
  two loTest_ok
    (terminal act115_128 act31_32 act10_16 signs_loTest_9_0)
    (terminal act115_128 act31_32 act10_16 signs_loTest_9_1)

private theorem signs_loTest_10_0 :
    ∀ i j k r, 0 < scale t58_64 t14_16 t5_8 (tables0 i) j k r := by
  decide +kernel

private theorem signs_loTest_10_1 :
    ∀ i j k r, 0 < scale t58_64 t14_16 t5_8 (tables1 i) j k r := by
  decide +kernel

theorem loTest_10 : Covers (Cube loTest) ⟨58,64⟩ ⟨14,16⟩ ⟨5,8⟩ :=
  two loTest_ok
    (terminal act58_64 act14_16 act5_8 signs_loTest_10_0)
    (terminal act58_64 act14_16 act5_8 signs_loTest_10_1)

private theorem signs_loTest_11_0 :
    ∀ i j k r, 0 < scale t58_64 t30_32 t5_8 (tables0 i) j k r := by
  decide +kernel

private theorem signs_loTest_11_1 :
    ∀ i j k r, 0 < scale t58_64 t30_32 t5_8 (tables1 i) j k r := by
  decide +kernel

theorem loTest_11 : Covers (Cube loTest) ⟨58,64⟩ ⟨30,32⟩ ⟨5,8⟩ :=
  two loTest_ok
    (terminal act58_64 act30_32 act5_8 signs_loTest_11_0)
    (terminal act58_64 act30_32 act5_8 signs_loTest_11_1)

private theorem signs_loTest_12_0 :
    ∀ i j k r, 0 < scale t116_128 t31_32 t5_8 (tables0 i) j k r := by
  decide +kernel

private theorem signs_loTest_12_1 :
    ∀ i j k r, 0 < scale t116_128 t31_32 t5_8 (tables1 i) j k r := by
  decide +kernel

theorem loTest_12 : Covers (Cube loTest) ⟨116,128⟩ ⟨31,32⟩ ⟨5,8⟩ :=
  two loTest_ok
    (terminal act116_128 act31_32 act5_8 signs_loTest_12_0)
    (terminal act116_128 act31_32 act5_8 signs_loTest_12_1)

end RA18.Fourth.Spin.Blend.T6
