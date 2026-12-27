module
public import RA18.SpinMaps
public import RA18.SpinBoost
public import RA18.SpinLow
@[expose] public section
/-! Kernel checks of all coefficients on the final dyadic boxes. -/
noncomputable section
namespace RA18.Fourth.Spin
open Box Cell
set_option maxHeartbeats 20000000
set_option maxRecDepth 24000

private theorem branch3 (A D : Pack)
    (q0 : ∀ i j k r, 0 < scale t0_2 t0_1 t0_1 (A i) j k r)
    (q1 : ∀ i j k r, 0 < scale t2_4 t0_1 t0_2 (A i) j k r)
    (q2 : ∀ i j k r, 0 < scale t2_4 t0_1 t1_2 (A i) j k r)
    (q3 : ∀ i j k r, 0 < scale t3_4 t0_1 t0_2 (D i) j k r)
    (q4 : ∀ i j k r, 0 < scale t6_8 t0_2 t2_4 (A i) j k r)
    (q5 : ∀ i j k r, 0 < scale t6_8 t2_4 t4_8 (A i) j k r)
    (q6 : ∀ i j k r, 0 < scale t6_8 t6_8 t4_8 (A i) j k r)
    (q7 : ∀ i j k r, 0 < scale t6_8 t14_16 t4_8 (A i) j k r)
    (q8 : ∀ i j k r, 0 < scale t6_8 t15_16 t4_8 (A i) j k r)
    (q9 : ∀ i j k r, 0 < scale t6_8 t2_4 t5_8 (A i) j k r)
    (q10 : ∀ i j k r, 0 < scale t6_8 t6_8 t5_8 (A i) j k r)
    (q11 : ∀ i j k r, 0 < scale t6_8 t7_8 t5_8 (A i) j k r)
    (q12 : ∀ i j k r, 0 < scale t6_8 t0_1 t3_4 (A i) j k r)
    (q13 : ∀ i j k r, 0 < scale t7_8 t0_2 t1_2 (D i) j k r)
    (q14 : ∀ i j k r, 0 < scale t7_8 t2_4 t2_4 (D i) j k r)
    (q15 : ∀ i j k r, 0 < scale t14_16 t3_4 t4_8 (D i) j k r)
    (q16 : ∀ i j k r, 0 < scale t14_16 t6_8 t10_16 (D i) j k r)
    (q17 : ∀ i j k r, 0 < scale t56_64 t7_8 t40_64 (D i) j k r)
    (q18 : ∀ i j k r, 0 < scale t56_64 t7_8 t41_64 (A i) j k r)
    (q19 : ∀ i j k r, 0 < scale t56_64 t7_8 t21_32 (A i) j k r)
    (q20 : ∀ i j k r, 0 < scale t57_64 t14_16 t10_16 (A i) j k r)
    (q21 : ∀ i j k r, 0 < scale t228_256 t15_16 t20_32 (D i) j k r)
    (q22 : ∀ i j k r, 0 < scale t228_256 t15_16 t21_32 (A i) j k r)
    (q23 : ∀ i j k r, 0 < scale t229_256 t15_16 t10_16 (D i) j k r)
    (q24 : ∀ i j k r, 0 < scale t115_128 t15_16 t10_16 (D i) j k r)
    (q25 : ∀ i j k r, 0 < scale t29_32 t7_8 t10_16 (D i) j k r)
    (q26 : ∀ i j k r, 0 < scale t14_16 t3_4 t11_16 (A i) j k r)
    (q27 : ∀ i j k r, 0 < scale t15_16 t3_4 t2_4 (D i) j k r)
    (q28 : ∀ i j k r, 0 < scale t7_8 t1_2 t3_4 (A i) j k r) : Choose A D :=
  Box.close A D (Box.forkX
    (boxL act0_2 act0_1 act0_1 q0)
    (Box.forkX
      (Box.forkZ
        (boxL act2_4 act0_1 act0_2 q1)
        (boxL act2_4 act0_1 act1_2 q2))
      (Box.forkZ
        (boxR act3_4 act0_1 act0_2 q3)
        (Box.forkX
          (Box.forkZ
            (Box.forkY
              (boxL act6_8 act0_2 act2_4 q4)
              (Box.forkZ
                (Box.forkY
                  (boxL act6_8 act2_4 act4_8 q5)
                  (Box.forkY
                    (boxL act6_8 act6_8 act4_8 q6)
                    (Box.forkY
                      (boxL act6_8 act14_16 act4_8 q7)
                      (boxL act6_8 act15_16 act4_8 q8))))
                (Box.forkY
                  (boxL act6_8 act2_4 act5_8 q9)
                  (Box.forkY
                    (boxL act6_8 act6_8 act5_8 q10)
                    (boxL act6_8 act7_8 act5_8 q11)))))
            (boxL act6_8 act0_1 act3_4 q12))
          (Box.forkY
            (boxR act7_8 act0_2 act1_2 q13)
            (Box.forkZ
              (Box.forkY
                (boxR act7_8 act2_4 act2_4 q14)
                (Box.forkX
                  (Box.forkZ
                    (boxR act14_16 act3_4 act4_8 q15)
                    (Box.forkZ
                      (Box.forkY
                        (boxR act14_16 act6_8 act10_16 q16)
                        (Box.forkX
                          (Box.forkX
                            (Box.forkZ
                              (Box.forkZ
                                (boxR act56_64 act7_8 act40_64 q17)
                                (boxL act56_64 act7_8 act41_64 q18))
                              (boxL act56_64 act7_8 act21_32 q19))
                            (Box.forkY
                              (boxL act57_64 act14_16 act10_16 q20)
                              (Box.forkX
                                (Box.forkX
                                  (Box.forkZ
                                    (boxR act228_256 act15_16 act20_32 q21)
                                    (boxL act228_256 act15_16 act21_32 q22))
                                  (boxR act229_256 act15_16 act10_16 q23))
                                (boxR act115_128 act15_16 act10_16 q24))))
                          (boxR act29_32 act7_8 act10_16 q25)))
                      (boxL act14_16 act3_4 act11_16 q26)))
                  (boxR act15_16 act3_4 act2_4 q27)))
              (boxL act7_8 act1_2 act3_4 q28)))))))

private theorem leaf3_0 : ∀ i j k r, 0 < scale t0_2 t0_1 t0_1 (Boost.tables i) j k r := by
  decide +kernel

private theorem leaf3_1 : ∀ i j k r, 0 < scale t2_4 t0_1 t0_2 (Boost.tables i) j k r := by
  decide +kernel

private theorem leaf3_2 : ∀ i j k r, 0 < scale t2_4 t0_1 t1_2 (Boost.tables i) j k r := by
  decide +kernel

private theorem leaf3_3 : ∀ i j k r, 0 < scale t3_4 t0_1 t0_2 (Low.tables i) j k r := by
  decide +kernel

private theorem leaf3_4 : ∀ i j k r, 0 < scale t6_8 t0_2 t2_4 (Boost.tables i) j k r := by
  decide +kernel

private theorem leaf3_5 : ∀ i j k r, 0 < scale t6_8 t2_4 t4_8 (Boost.tables i) j k r := by
  decide +kernel

private theorem leaf3_6 : ∀ i j k r, 0 < scale t6_8 t6_8 t4_8 (Boost.tables i) j k r := by
  decide +kernel

private theorem leaf3_7 : ∀ i j k r, 0 < scale t6_8 t14_16 t4_8 (Boost.tables i) j k r := by
  decide +kernel

private theorem leaf3_8 : ∀ i j k r, 0 < scale t6_8 t15_16 t4_8 (Boost.tables i) j k r := by
  decide +kernel

private theorem leaf3_9 : ∀ i j k r, 0 < scale t6_8 t2_4 t5_8 (Boost.tables i) j k r := by
  decide +kernel

private theorem leaf3_10 : ∀ i j k r, 0 < scale t6_8 t6_8 t5_8 (Boost.tables i) j k r := by
  decide +kernel

private theorem leaf3_11 : ∀ i j k r, 0 < scale t6_8 t7_8 t5_8 (Boost.tables i) j k r := by
  decide +kernel

private theorem leaf3_12 : ∀ i j k r, 0 < scale t6_8 t0_1 t3_4 (Boost.tables i) j k r := by
  decide +kernel

private theorem leaf3_13 : ∀ i j k r, 0 < scale t7_8 t0_2 t1_2 (Low.tables i) j k r := by
  decide +kernel

private theorem leaf3_14 : ∀ i j k r, 0 < scale t7_8 t2_4 t2_4 (Low.tables i) j k r := by
  decide +kernel

private theorem leaf3_15 : ∀ i j k r, 0 < scale t14_16 t3_4 t4_8 (Low.tables i) j k r := by
  decide +kernel

private theorem leaf3_16 : ∀ i j k r, 0 < scale t14_16 t6_8 t10_16 (Low.tables i) j k r := by
  decide +kernel

private theorem leaf3_17 : ∀ i j k r, 0 < scale t56_64 t7_8 t40_64 (Low.tables i) j k r := by
  decide +kernel

private theorem leaf3_18 : ∀ i j k r, 0 < scale t56_64 t7_8 t41_64 (Boost.tables i) j k r := by
  decide +kernel

private theorem leaf3_19 : ∀ i j k r, 0 < scale t56_64 t7_8 t21_32 (Boost.tables i) j k r := by
  decide +kernel

private theorem leaf3_20 : ∀ i j k r, 0 < scale t57_64 t14_16 t10_16 (Boost.tables i) j k r := by
  decide +kernel

private theorem leaf3_21 : ∀ i j k r, 0 < scale t228_256 t15_16 t20_32 (Low.tables i) j k r := by
  decide +kernel

private theorem leaf3_22 : ∀ i j k r, 0 < scale t228_256 t15_16 t21_32 (Boost.tables i) j k r := by
  decide +kernel

private theorem leaf3_23 : ∀ i j k r, 0 < scale t229_256 t15_16 t10_16 (Low.tables i) j k r := by
  decide +kernel

private theorem leaf3_24 : ∀ i j k r, 0 < scale t115_128 t15_16 t10_16 (Low.tables i) j k r := by
  decide +kernel

private theorem leaf3_25 : ∀ i j k r, 0 < scale t29_32 t7_8 t10_16 (Low.tables i) j k r := by
  decide +kernel

private theorem leaf3_26 : ∀ i j k r, 0 < scale t14_16 t3_4 t11_16 (Boost.tables i) j k r := by
  decide +kernel

private theorem leaf3_27 : ∀ i j k r, 0 < scale t15_16 t3_4 t2_4 (Low.tables i) j k r := by
  decide +kernel

private theorem leaf3_28 : ∀ i j k r, 0 < scale t7_8 t1_2 t3_4 (Boost.tables i) j k r := by
  decide +kernel

theorem data3 : Choose Boost.tables Low.tables :=
  branch3 _ _
    leaf3_0 leaf3_1 leaf3_2 leaf3_3 leaf3_4 leaf3_5
    leaf3_6 leaf3_7 leaf3_8 leaf3_9 leaf3_10 leaf3_11
    leaf3_12 leaf3_13 leaf3_14 leaf3_15 leaf3_16 leaf3_17
    leaf3_18 leaf3_19 leaf3_20 leaf3_21 leaf3_22 leaf3_23
    leaf3_24 leaf3_25 leaf3_26 leaf3_27 leaf3_28

end RA18.Fourth.Spin
