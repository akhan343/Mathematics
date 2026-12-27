module
public import RA18.SpinBlendMaps
public import RA18.SpinBlendT3
@[expose] public section
/-! Check every box using test 3. -/
noncomputable section
namespace RA18.Fourth.Spin.Blend.T3
open Box Map
set_option maxHeartbeats 20000000
set_option maxRecDepth 26000

private theorem signs_loTest_0_0 :
    ∀ i j k r, 0 < scale t6_8 t0_1 t1_4 (tables0 i) j k r := by
  decide +kernel

private theorem signs_loTest_0_1 :
    ∀ i j k r, 0 < scale t6_8 t0_1 t1_4 (tables1 i) j k r := by
  decide +kernel

theorem loTest_0 : Covers (Cube loTest) ⟨6,8⟩ ⟨0,1⟩ ⟨1,4⟩ :=
  two loTest_ok
    (terminal act6_8 act0_1 act1_4 signs_loTest_0_0)
    (terminal act6_8 act0_1 act1_4 signs_loTest_0_1)

private theorem signs_loTest_1_0 :
    ∀ i j k r, 0 < scale t6_8 t14_16 t4_8 (tables0 i) j k r := by
  decide +kernel

private theorem signs_loTest_1_1 :
    ∀ i j k r, 0 < scale t6_8 t14_16 t4_8 (tables1 i) j k r := by
  decide +kernel

theorem loTest_1 : Covers (Cube loTest) ⟨6,8⟩ ⟨14,16⟩ ⟨4,8⟩ :=
  two loTest_ok
    (terminal act6_8 act14_16 act4_8 signs_loTest_1_0)
    (terminal act6_8 act14_16 act4_8 signs_loTest_1_1)

private theorem signs_loTest_2_0 :
    ∀ i j k r, 0 < scale t13_16 t30_32 t9_16 (tables0 i) j k r := by
  decide +kernel

private theorem signs_loTest_2_1 :
    ∀ i j k r, 0 < scale t13_16 t30_32 t9_16 (tables1 i) j k r := by
  decide +kernel

theorem loTest_2 : Covers (Cube loTest) ⟨13,16⟩ ⟨30,32⟩ ⟨9,16⟩ :=
  two loTest_ok
    (terminal act13_16 act30_32 act9_16 signs_loTest_2_0)
    (terminal act13_16 act30_32 act9_16 signs_loTest_2_1)

private theorem signs_loTest_3_0 :
    ∀ i j k r, 0 < scale t54_64 t62_64 t9_16 (tables0 i) j k r := by
  decide +kernel

private theorem signs_loTest_3_1 :
    ∀ i j k r, 0 < scale t54_64 t62_64 t9_16 (tables1 i) j k r := by
  decide +kernel

theorem loTest_3 : Covers (Cube loTest) ⟨54,64⟩ ⟨62,64⟩ ⟨9,16⟩ :=
  two loTest_ok
    (terminal act54_64 act62_64 act9_16 signs_loTest_3_0)
    (terminal act54_64 act62_64 act9_16 signs_loTest_3_1)

private theorem signs_loTest_4_0 :
    ∀ i j k r, 0 < scale t26_32 t63_64 t9_16 (tables0 i) j k r := by
  decide +kernel

private theorem signs_loTest_4_1 :
    ∀ i j k r, 0 < scale t26_32 t63_64 t9_16 (tables1 i) j k r := by
  decide +kernel

theorem loTest_4 : Covers (Cube loTest) ⟨26,32⟩ ⟨63,64⟩ ⟨9,16⟩ :=
  two loTest_ok
    (terminal act26_32 act63_64 act9_16 signs_loTest_4_0)
    (terminal act26_32 act63_64 act9_16 signs_loTest_4_1)

private theorem signs_loTest_5_0 :
    ∀ i j k r, 0 < scale t54_64 t63_64 t9_16 (tables0 i) j k r := by
  decide +kernel

private theorem signs_loTest_5_1 :
    ∀ i j k r, 0 < scale t54_64 t63_64 t9_16 (tables1 i) j k r := by
  decide +kernel

theorem loTest_5 : Covers (Cube loTest) ⟨54,64⟩ ⟨63,64⟩ ⟨9,16⟩ :=
  two loTest_ok
    (terminal act54_64 act63_64 act9_16 signs_loTest_5_0)
    (terminal act54_64 act63_64 act9_16 signs_loTest_5_1)

private theorem signs_loTest_6_0 :
    ∀ i j k r, 0 < scale t110_128 t63_64 t9_16 (tables0 i) j k r := by
  decide +kernel

private theorem signs_loTest_6_1 :
    ∀ i j k r, 0 < scale t110_128 t63_64 t9_16 (tables1 i) j k r := by
  decide +kernel

theorem loTest_6 : Covers (Cube loTest) ⟨110,128⟩ ⟨63,64⟩ ⟨9,16⟩ :=
  two loTest_ok
    (terminal act110_128 act63_64 act9_16 signs_loTest_6_0)
    (terminal act110_128 act63_64 act9_16 signs_loTest_6_1)

private theorem signs_loTest_7_0 :
    ∀ i j k r, 0 < scale t13_16 t14_16 t5_8 (tables0 i) j k r := by
  decide +kernel

private theorem signs_loTest_7_1 :
    ∀ i j k r, 0 < scale t13_16 t14_16 t5_8 (tables1 i) j k r := by
  decide +kernel

theorem loTest_7 : Covers (Cube loTest) ⟨13,16⟩ ⟨14,16⟩ ⟨5,8⟩ :=
  two loTest_ok
    (terminal act13_16 act14_16 act5_8 signs_loTest_7_0)
    (terminal act13_16 act14_16 act5_8 signs_loTest_7_1)

private theorem signs_loTest_8_0 :
    ∀ i j k r, 0 < scale t13_16 t30_32 t5_8 (tables0 i) j k r := by
  decide +kernel

private theorem signs_loTest_8_1 :
    ∀ i j k r, 0 < scale t13_16 t30_32 t5_8 (tables1 i) j k r := by
  decide +kernel

theorem loTest_8 : Covers (Cube loTest) ⟨13,16⟩ ⟨30,32⟩ ⟨5,8⟩ :=
  two loTest_ok
    (terminal act13_16 act30_32 act5_8 signs_loTest_8_0)
    (terminal act13_16 act30_32 act5_8 signs_loTest_8_1)

private theorem signs_loTest_9_0 :
    ∀ i j k r, 0 < scale t54_64 t62_64 t10_16 (tables0 i) j k r := by
  decide +kernel

private theorem signs_loTest_9_1 :
    ∀ i j k r, 0 < scale t54_64 t62_64 t10_16 (tables1 i) j k r := by
  decide +kernel

theorem loTest_9 : Covers (Cube loTest) ⟨54,64⟩ ⟨62,64⟩ ⟨10,16⟩ :=
  two loTest_ok
    (terminal act54_64 act62_64 act10_16 signs_loTest_9_0)
    (terminal act54_64 act62_64 act10_16 signs_loTest_9_1)

private theorem signs_loTest_10_0 :
    ∀ i j k r, 0 < scale t110_128 t62_64 t10_16 (tables0 i) j k r := by
  decide +kernel

private theorem signs_loTest_10_1 :
    ∀ i j k r, 0 < scale t110_128 t62_64 t10_16 (tables1 i) j k r := by
  decide +kernel

theorem loTest_10 : Covers (Cube loTest) ⟨110,128⟩ ⟨62,64⟩ ⟨10,16⟩ :=
  two loTest_ok
    (terminal act110_128 act62_64 act10_16 signs_loTest_10_0)
    (terminal act110_128 act62_64 act10_16 signs_loTest_10_1)

private theorem signs_loTest_11_0 :
    ∀ i j k r, 0 < scale t54_64 t126_128 t5_8 (tables0 i) j k r := by
  decide +kernel

private theorem signs_loTest_11_1 :
    ∀ i j k r, 0 < scale t54_64 t126_128 t5_8 (tables1 i) j k r := by
  decide +kernel

theorem loTest_11 : Covers (Cube loTest) ⟨54,64⟩ ⟨126,128⟩ ⟨5,8⟩ :=
  two loTest_ok
    (terminal act54_64 act126_128 act5_8 signs_loTest_11_0)
    (terminal act54_64 act126_128 act5_8 signs_loTest_11_1)

private theorem signs_loTest_12_0 :
    ∀ i j k r, 0 < scale t110_128 t126_128 t5_8 (tables0 i) j k r := by
  decide +kernel

private theorem signs_loTest_12_1 :
    ∀ i j k r, 0 < scale t110_128 t126_128 t5_8 (tables1 i) j k r := by
  decide +kernel

theorem loTest_12 : Covers (Cube loTest) ⟨110,128⟩ ⟨126,128⟩ ⟨5,8⟩ :=
  two loTest_ok
    (terminal act110_128 act126_128 act5_8 signs_loTest_12_0)
    (terminal act110_128 act126_128 act5_8 signs_loTest_12_1)

private theorem signs_loTest_13_0 :
    ∀ i j k r, 0 < scale t222_256 t126_128 t5_8 (tables0 i) j k r := by
  decide +kernel

private theorem signs_loTest_13_1 :
    ∀ i j k r, 0 < scale t222_256 t126_128 t5_8 (tables1 i) j k r := by
  decide +kernel

theorem loTest_13 : Covers (Cube loTest) ⟨222,256⟩ ⟨126,128⟩ ⟨5,8⟩ :=
  two loTest_ok
    (terminal act222_256 act126_128 act5_8 signs_loTest_13_0)
    (terminal act222_256 act126_128 act5_8 signs_loTest_13_1)

private theorem signs_loTest_14_0 :
    ∀ i j k r, 0 < scale t13_16 t127_128 t5_8 (tables0 i) j k r := by
  decide +kernel

private theorem signs_loTest_14_1 :
    ∀ i j k r, 0 < scale t13_16 t127_128 t5_8 (tables1 i) j k r := by
  decide +kernel

theorem loTest_14 : Covers (Cube loTest) ⟨13,16⟩ ⟨127,128⟩ ⟨5,8⟩ :=
  two loTest_ok
    (terminal act13_16 act127_128 act5_8 signs_loTest_14_0)
    (terminal act13_16 act127_128 act5_8 signs_loTest_14_1)

private theorem signs_loTest_15_0 :
    ∀ i j k r, 0 < scale t56_64 t6_8 t4_8 (tables0 i) j k r := by
  decide +kernel

private theorem signs_loTest_15_1 :
    ∀ i j k r, 0 < scale t56_64 t6_8 t4_8 (tables1 i) j k r := by
  decide +kernel

theorem loTest_15 : Covers (Cube loTest) ⟨56,64⟩ ⟨6,8⟩ ⟨4,8⟩ :=
  two loTest_ok
    (terminal act56_64 act6_8 act4_8 signs_loTest_15_0)
    (terminal act56_64 act6_8 act4_8 signs_loTest_15_1)

private theorem signs_loTest_16_0 :
    ∀ i j k r, 0 < scale t57_64 t6_8 t9_16 (tables0 i) j k r := by
  decide +kernel

private theorem signs_loTest_16_1 :
    ∀ i j k r, 0 < scale t57_64 t6_8 t9_16 (tables1 i) j k r := by
  decide +kernel

theorem loTest_16 : Covers (Cube loTest) ⟨57,64⟩ ⟨6,8⟩ ⟨9,16⟩ :=
  two loTest_ok
    (terminal act57_64 act6_8 act9_16 signs_loTest_16_0)
    (terminal act57_64 act6_8 act9_16 signs_loTest_16_1)

private theorem signs_loTest_17_0 :
    ∀ i j k r, 0 < scale t58_64 t2_4 t4_8 (tables0 i) j k r := by
  decide +kernel

private theorem signs_loTest_17_1 :
    ∀ i j k r, 0 < scale t58_64 t2_4 t4_8 (tables1 i) j k r := by
  decide +kernel

theorem loTest_17 : Covers (Cube loTest) ⟨58,64⟩ ⟨2,4⟩ ⟨4,8⟩ :=
  two loTest_ok
    (terminal act58_64 act2_4 act4_8 signs_loTest_17_0)
    (terminal act58_64 act2_4 act4_8 signs_loTest_17_1)

private theorem signs_loTest_18_0 :
    ∀ i j k r, 0 < scale t14_16 t2_4 t5_8 (tables0 i) j k r := by
  decide +kernel

private theorem signs_loTest_18_1 :
    ∀ i j k r, 0 < scale t14_16 t2_4 t5_8 (tables1 i) j k r := by
  decide +kernel

theorem loTest_18 : Covers (Cube loTest) ⟨14,16⟩ ⟨2,4⟩ ⟨5,8⟩ :=
  two loTest_ok
    (terminal act14_16 act2_4 act5_8 signs_loTest_18_0)
    (terminal act14_16 act2_4 act5_8 signs_loTest_18_1)

private theorem signs_loTest_19_0 :
    ∀ i j k r, 0 < scale t28_32 t6_8 t5_8 (tables0 i) j k r := by
  decide +kernel

private theorem signs_loTest_19_1 :
    ∀ i j k r, 0 < scale t28_32 t6_8 t5_8 (tables1 i) j k r := by
  decide +kernel

theorem loTest_19 : Covers (Cube loTest) ⟨28,32⟩ ⟨6,8⟩ ⟨5,8⟩ :=
  two loTest_ok
    (terminal act28_32 act6_8 act5_8 signs_loTest_19_0)
    (terminal act28_32 act6_8 act5_8 signs_loTest_19_1)

private theorem signs_loTest_20_0 :
    ∀ i j k r, 0 < scale t56_64 t15_16 t11_16 (tables0 i) j k r := by
  decide +kernel

private theorem signs_loTest_20_1 :
    ∀ i j k r, 0 < scale t56_64 t15_16 t11_16 (tables1 i) j k r := by
  decide +kernel

theorem loTest_20 : Covers (Cube loTest) ⟨56,64⟩ ⟨15,16⟩ ⟨11,16⟩ :=
  two loTest_ok
    (terminal act56_64 act15_16 act11_16 signs_loTest_20_0)
    (terminal act56_64 act15_16 act11_16 signs_loTest_20_1)

end RA18.Fourth.Spin.Blend.T3
