module
public import RA18.SpinFlagMaps
public import RA18.SpinFlagTable
@[expose] public section
/-! Kernel checks of all coefficients on the final dyadic boxes. -/
noncomputable section
namespace RA18.Fourth.Spin.Flag
open Box Cell
set_option maxHeartbeats 20000000
set_option maxRecDepth 24000

private theorem branch2 (A D : Pack)
    (q0 : ∀ i j k r, 0 < scale t0_2 t0_1 t0_2 (A i) j k r)
    (q1 : ∀ i j k r, 0 < scale t2_4 t0_1 t0_2 (A i) j k r)
    (q2 : ∀ i j k r, 0 < scale t3_4 t0_1 t0_2 (A i) j k r)
    (q3 : ∀ i j k r, 0 < scale t0_2 t0_1 t2_4 (A i) j k r)
    (q4 : ∀ i j k r, 0 < scale t0_2 t0_1 t3_4 (A i) j k r)
    (q5 : ∀ i j k r, 0 < scale t1_2 t0_2 t1_2 (A i) j k r)
    (q6 : ∀ i j k r, 0 < scale t2_4 t2_4 t2_4 (A i) j k r)
    (q7 : ∀ i j k r, 0 < scale t2_4 t6_8 t2_4 (A i) j k r)
    (q8 : ∀ i j k r, 0 < scale t2_4 t14_16 t2_4 (A i) j k r)
    (q9 : ∀ i j k r, 0 < scale t2_4 t30_32 t4_8 (A i) j k r)
    (q10 : ∀ i j k r, 0 < scale t2_4 t31_32 t8_16 (A i) j k r)
    (q11 : ∀ i j k r, 0 < scale t4_8 t31_32 t9_16 (A i) j k r)
    (q12 : ∀ i j k r, 0 < scale t10_16 t31_32 t9_16 (A i) j k r)
    (q13 : ∀ i j k r, 0 < scale t22_32 t31_32 t9_16 (A i) j k r)
    (q14 : ∀ i j k r, 0 < scale t23_32 t62_64 t9_16 (A i) j k r)
    (q15 : ∀ i j k r, 0 < scale t23_32 t63_64 t18_32 (A i) j k r)
    (q16 : ∀ i j k r, 0 < scale t23_32 t63_64 t19_32 (A i) j k r)
    (q17 : ∀ i j k r, 0 < scale t4_8 t15_16 t5_8 (A i) j k r)
    (q18 : ∀ i j k r, 0 < scale t5_8 t30_32 t5_8 (A i) j k r)
    (q19 : ∀ i j k r, 0 < scale t10_16 t31_32 t20_32 (A i) j k r)
    (q20 : ∀ i j k r, 0 < scale t10_16 t31_32 t21_32 (A i) j k r)
    (q21 : ∀ i j k r, 0 < scale t11_16 t62_64 t10_16 (A i) j k r)
    (q22 : ∀ i j k r, 0 < scale t44_64 t63_64 t20_32 (A i) j k r)
    (q23 : ∀ i j k r, 0 < scale t45_64 t63_64 t20_32 (A i) j k r)
    (q24 : ∀ i j k r, 0 < scale t23_32 t63_64 t20_32 (A i) j k r)
    (q25 : ∀ i j k r, 0 < scale t11_16 t63_64 t21_32 (A i) j k r)
    (q26 : ∀ i j k r, 0 < scale t5_8 t31_32 t11_16 (A i) j k r)
    (q27 : ∀ i j k r, 0 < scale t2_4 t2_4 t3_4 (A i) j k r)
    (q28 : ∀ i j k r, 0 < scale t2_4 t6_8 t3_4 (A i) j k r)
    (q29 : ∀ i j k r, 0 < scale t2_4 t14_16 t3_4 (A i) j k r)
    (q30 : ∀ i j k r, 0 < scale t2_4 t15_16 t3_4 (A i) j k r)
    (q31 : ∀ i j k r, 0 < scale t3_4 t2_4 t2_4 (A i) j k r)
    (q32 : ∀ i j k r, 0 < scale t3_4 t6_8 t2_4 (A i) j k r)
    (q33 : ∀ i j k r, 0 < scale t6_8 t14_16 t4_8 (A i) j k r)
    (q34 : ∀ i j k r, 0 < scale t6_8 t30_32 t4_8 (A i) j k r)
    (q35 : ∀ i j k r, 0 < scale t6_8 t31_32 t8_16 (A i) j k r)
    (q36 : ∀ i j k r, 0 < scale t6_8 t31_32 t9_16 (A i) j k r)
    (q37 : ∀ i j k r, 0 < scale t7_8 t7_8 t4_8 (A i) j k r)
    (q38 : ∀ i j k r, 0 < scale t3_4 t14_16 t5_8 (A i) j k r)
    (q39 : ∀ i j k r, 0 < scale t3_4 t30_32 t5_8 (A i) j k r)
    (q40 : ∀ i j k r, 0 < scale t6_8 t62_64 t5_8 (A i) j k r)
    (q41 : ∀ i j k r, 0 < scale t6_8 t63_64 t5_8 (A i) j k r)
    (q42 : ∀ i j k r, 0 < scale t7_8 t31_32 t5_8 (A i) j k r)
    (q43 : ∀ i j k r, 0 < scale t3_4 t2_4 t3_4 (A i) j k r)
    (q44 : ∀ i j k r, 0 < scale t3_4 t6_8 t3_4 (A i) j k r)
    (q45 : ∀ i j k r, 0 < scale t3_4 t14_16 t3_4 (A i) j k r)
    (q46 : ∀ i j k r, 0 < scale t3_4 t15_16 t3_4 (A i) j k r) : Choose A D :=
  Box.close A D (Box.forkZ
    (Box.forkX
      (boxL act0_2 act0_1 act0_2 q0)
      (Box.forkX
        (boxL act2_4 act0_1 act0_2 q1)
        (boxL act3_4 act0_1 act0_2 q2)))
    (Box.forkX
      (Box.forkZ
        (boxL act0_2 act0_1 act2_4 q3)
        (boxL act0_2 act0_1 act3_4 q4))
      (Box.forkY
        (boxL act1_2 act0_2 act1_2 q5)
        (Box.forkX
          (Box.forkZ
            (Box.forkY
              (boxL act2_4 act2_4 act2_4 q6)
              (Box.forkY
                (boxL act2_4 act6_8 act2_4 q7)
                (Box.forkY
                  (boxL act2_4 act14_16 act2_4 q8)
                  (Box.forkZ
                    (Box.forkY
                      (boxL act2_4 act30_32 act4_8 q9)
                      (Box.forkZ
                        (boxL act2_4 act31_32 act8_16 q10)
                        (Box.forkX
                          (boxL act4_8 act31_32 act9_16 q11)
                          (Box.forkX
                            (boxL act10_16 act31_32 act9_16 q12)
                            (Box.forkX
                              (boxL act22_32 act31_32 act9_16 q13)
                              (Box.forkY
                                (boxL act23_32 act62_64 act9_16 q14)
                                (Box.forkZ
                                  (boxL act23_32 act63_64 act18_32 q15)
                                  (boxL act23_32 act63_64 act19_32 q16))))))))
                    (Box.forkX
                      (boxL act4_8 act15_16 act5_8 q17)
                      (Box.forkY
                        (boxL act5_8 act30_32 act5_8 q18)
                        (Box.forkZ
                          (Box.forkX
                            (Box.forkZ
                              (boxL act10_16 act31_32 act20_32 q19)
                              (boxL act10_16 act31_32 act21_32 q20))
                            (Box.forkY
                              (boxL act11_16 act62_64 act10_16 q21)
                              (Box.forkZ
                                (Box.forkX
                                  (Box.forkX
                                    (boxL act44_64 act63_64 act20_32 q22)
                                    (boxL act45_64 act63_64 act20_32 q23))
                                  (boxL act23_32 act63_64 act20_32 q24))
                                (boxL act11_16 act63_64 act21_32 q25))))
                          (boxL act5_8 act31_32 act11_16 q26))))))))
            (Box.forkY
              (boxL act2_4 act2_4 act3_4 q27)
              (Box.forkY
                (boxL act2_4 act6_8 act3_4 q28)
                (Box.forkY
                  (boxL act2_4 act14_16 act3_4 q29)
                  (boxL act2_4 act15_16 act3_4 q30)))))
          (Box.forkZ
            (Box.forkY
              (boxL act3_4 act2_4 act2_4 q31)
              (Box.forkY
                (boxL act3_4 act6_8 act2_4 q32)
                (Box.forkZ
                  (Box.forkX
                    (Box.forkY
                      (boxL act6_8 act14_16 act4_8 q33)
                      (Box.forkY
                        (boxL act6_8 act30_32 act4_8 q34)
                        (Box.forkZ
                          (boxL act6_8 act31_32 act8_16 q35)
                          (boxL act6_8 act31_32 act9_16 q36))))
                    (boxL act7_8 act7_8 act4_8 q37))
                  (Box.forkY
                    (boxL act3_4 act14_16 act5_8 q38)
                    (Box.forkY
                      (boxL act3_4 act30_32 act5_8 q39)
                      (Box.forkX
                        (Box.forkY
                          (boxL act6_8 act62_64 act5_8 q40)
                          (boxL act6_8 act63_64 act5_8 q41))
                        (boxL act7_8 act31_32 act5_8 q42)))))))
            (Box.forkY
              (boxL act3_4 act2_4 act3_4 q43)
              (Box.forkY
                (boxL act3_4 act6_8 act3_4 q44)
                (Box.forkY
                  (boxL act3_4 act14_16 act3_4 q45)
                  (boxL act3_4 act15_16 act3_4 q46)))))))))

private theorem leaf2_0 : ∀ i j k r, 0 < scale t0_2 t0_1 t0_2 (FlagTable.tables i) j k r := by
  decide +kernel

private theorem leaf2_1 : ∀ i j k r, 0 < scale t2_4 t0_1 t0_2 (FlagTable.tables i) j k r := by
  decide +kernel

private theorem leaf2_2 : ∀ i j k r, 0 < scale t3_4 t0_1 t0_2 (FlagTable.tables i) j k r := by
  decide +kernel

private theorem leaf2_3 : ∀ i j k r, 0 < scale t0_2 t0_1 t2_4 (FlagTable.tables i) j k r := by
  decide +kernel

private theorem leaf2_4 : ∀ i j k r, 0 < scale t0_2 t0_1 t3_4 (FlagTable.tables i) j k r := by
  decide +kernel

private theorem leaf2_5 : ∀ i j k r, 0 < scale t1_2 t0_2 t1_2 (FlagTable.tables i) j k r := by
  decide +kernel

private theorem leaf2_6 : ∀ i j k r, 0 < scale t2_4 t2_4 t2_4 (FlagTable.tables i) j k r := by
  decide +kernel

private theorem leaf2_7 : ∀ i j k r, 0 < scale t2_4 t6_8 t2_4 (FlagTable.tables i) j k r := by
  decide +kernel

private theorem leaf2_8 : ∀ i j k r, 0 < scale t2_4 t14_16 t2_4 (FlagTable.tables i) j k r := by
  decide +kernel

private theorem leaf2_9 : ∀ i j k r, 0 < scale t2_4 t30_32 t4_8 (FlagTable.tables i) j k r := by
  decide +kernel

private theorem leaf2_10 : ∀ i j k r, 0 < scale t2_4 t31_32 t8_16 (FlagTable.tables i) j k r := by
  decide +kernel

private theorem leaf2_11 : ∀ i j k r, 0 < scale t4_8 t31_32 t9_16 (FlagTable.tables i) j k r := by
  decide +kernel

private theorem leaf2_12 : ∀ i j k r, 0 < scale t10_16 t31_32 t9_16 (FlagTable.tables i) j k r := by
  decide +kernel

private theorem leaf2_13 : ∀ i j k r, 0 < scale t22_32 t31_32 t9_16 (FlagTable.tables i) j k r := by
  decide +kernel

private theorem leaf2_14 : ∀ i j k r, 0 < scale t23_32 t62_64 t9_16 (FlagTable.tables i) j k r := by
  decide +kernel

private theorem leaf2_15 : ∀ i j k r, 0 < scale t23_32 t63_64 t18_32 (FlagTable.tables i) j k r := by
  decide +kernel

private theorem leaf2_16 : ∀ i j k r, 0 < scale t23_32 t63_64 t19_32 (FlagTable.tables i) j k r := by
  decide +kernel

private theorem leaf2_17 : ∀ i j k r, 0 < scale t4_8 t15_16 t5_8 (FlagTable.tables i) j k r := by
  decide +kernel

private theorem leaf2_18 : ∀ i j k r, 0 < scale t5_8 t30_32 t5_8 (FlagTable.tables i) j k r := by
  decide +kernel

private theorem leaf2_19 : ∀ i j k r, 0 < scale t10_16 t31_32 t20_32 (FlagTable.tables i) j k r := by
  decide +kernel

private theorem leaf2_20 : ∀ i j k r, 0 < scale t10_16 t31_32 t21_32 (FlagTable.tables i) j k r := by
  decide +kernel

private theorem leaf2_21 : ∀ i j k r, 0 < scale t11_16 t62_64 t10_16 (FlagTable.tables i) j k r := by
  decide +kernel

private theorem leaf2_22 : ∀ i j k r, 0 < scale t44_64 t63_64 t20_32 (FlagTable.tables i) j k r := by
  decide +kernel

private theorem leaf2_23 : ∀ i j k r, 0 < scale t45_64 t63_64 t20_32 (FlagTable.tables i) j k r := by
  decide +kernel

private theorem leaf2_24 : ∀ i j k r, 0 < scale t23_32 t63_64 t20_32 (FlagTable.tables i) j k r := by
  decide +kernel

private theorem leaf2_25 : ∀ i j k r, 0 < scale t11_16 t63_64 t21_32 (FlagTable.tables i) j k r := by
  decide +kernel

private theorem leaf2_26 : ∀ i j k r, 0 < scale t5_8 t31_32 t11_16 (FlagTable.tables i) j k r := by
  decide +kernel

private theorem leaf2_27 : ∀ i j k r, 0 < scale t2_4 t2_4 t3_4 (FlagTable.tables i) j k r := by
  decide +kernel

private theorem leaf2_28 : ∀ i j k r, 0 < scale t2_4 t6_8 t3_4 (FlagTable.tables i) j k r := by
  decide +kernel

private theorem leaf2_29 : ∀ i j k r, 0 < scale t2_4 t14_16 t3_4 (FlagTable.tables i) j k r := by
  decide +kernel

private theorem leaf2_30 : ∀ i j k r, 0 < scale t2_4 t15_16 t3_4 (FlagTable.tables i) j k r := by
  decide +kernel

private theorem leaf2_31 : ∀ i j k r, 0 < scale t3_4 t2_4 t2_4 (FlagTable.tables i) j k r := by
  decide +kernel

private theorem leaf2_32 : ∀ i j k r, 0 < scale t3_4 t6_8 t2_4 (FlagTable.tables i) j k r := by
  decide +kernel

private theorem leaf2_33 : ∀ i j k r, 0 < scale t6_8 t14_16 t4_8 (FlagTable.tables i) j k r := by
  decide +kernel

private theorem leaf2_34 : ∀ i j k r, 0 < scale t6_8 t30_32 t4_8 (FlagTable.tables i) j k r := by
  decide +kernel

private theorem leaf2_35 : ∀ i j k r, 0 < scale t6_8 t31_32 t8_16 (FlagTable.tables i) j k r := by
  decide +kernel

private theorem leaf2_36 : ∀ i j k r, 0 < scale t6_8 t31_32 t9_16 (FlagTable.tables i) j k r := by
  decide +kernel

private theorem leaf2_37 : ∀ i j k r, 0 < scale t7_8 t7_8 t4_8 (FlagTable.tables i) j k r := by
  decide +kernel

private theorem leaf2_38 : ∀ i j k r, 0 < scale t3_4 t14_16 t5_8 (FlagTable.tables i) j k r := by
  decide +kernel

private theorem leaf2_39 : ∀ i j k r, 0 < scale t3_4 t30_32 t5_8 (FlagTable.tables i) j k r := by
  decide +kernel

private theorem leaf2_40 : ∀ i j k r, 0 < scale t6_8 t62_64 t5_8 (FlagTable.tables i) j k r := by
  decide +kernel

private theorem leaf2_41 : ∀ i j k r, 0 < scale t6_8 t63_64 t5_8 (FlagTable.tables i) j k r := by
  decide +kernel

private theorem leaf2_42 : ∀ i j k r, 0 < scale t7_8 t31_32 t5_8 (FlagTable.tables i) j k r := by
  decide +kernel

private theorem leaf2_43 : ∀ i j k r, 0 < scale t3_4 t2_4 t3_4 (FlagTable.tables i) j k r := by
  decide +kernel

private theorem leaf2_44 : ∀ i j k r, 0 < scale t3_4 t6_8 t3_4 (FlagTable.tables i) j k r := by
  decide +kernel

private theorem leaf2_45 : ∀ i j k r, 0 < scale t3_4 t14_16 t3_4 (FlagTable.tables i) j k r := by
  decide +kernel

private theorem leaf2_46 : ∀ i j k r, 0 < scale t3_4 t15_16 t3_4 (FlagTable.tables i) j k r := by
  decide +kernel

theorem data2 : Choose FlagTable.tables FlagTable.tables :=
  branch2 _ _
    leaf2_0 leaf2_1 leaf2_2 leaf2_3 leaf2_4 leaf2_5
    leaf2_6 leaf2_7 leaf2_8 leaf2_9 leaf2_10 leaf2_11
    leaf2_12 leaf2_13 leaf2_14 leaf2_15 leaf2_16 leaf2_17
    leaf2_18 leaf2_19 leaf2_20 leaf2_21 leaf2_22 leaf2_23
    leaf2_24 leaf2_25 leaf2_26 leaf2_27 leaf2_28 leaf2_29
    leaf2_30 leaf2_31 leaf2_32 leaf2_33 leaf2_34 leaf2_35
    leaf2_36 leaf2_37 leaf2_38 leaf2_39 leaf2_40 leaf2_41
    leaf2_42 leaf2_43 leaf2_44 leaf2_45 leaf2_46

end RA18.Fourth.Spin.Flag
