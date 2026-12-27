module
public import RA18.SpinSharpSign0
public import RA18.SpinSharpSign1
public import RA18.SpinSharpSign2
public import RA18.SpinSharpSign3
public import RA18.SpinSharpSign4
public import RA18.SpinSharpSign5
public import RA18.SpinSharpSign6
public import RA18.SpinSharpSign7
public import RA18.SpinSharpSign8
public import RA18.SpinSharpSign9
public import RA18.SpinSharpSign10
public import RA18.SpinSharpSign11
@[expose] public section
/-! Verify the cover of the cube in each variance regime. -/
noncomputable section
namespace RA18.Fourth.Spin.Sharp
open Box Blend
set_option maxHeartbeats 20000000
set_option maxRecDepth 26000

theorem highTest_cover : Covers (Cube highTest) whole whole whole :=
  (stepX
    (stepZ
      T0.highTest_0
      T0.highTest_1)
    (stepZ
      T1.highTest_0
      (stepX
        (stepZ
          T0.highTest_2
          T0.highTest_3)
        (stepZ
          (stepZ
            (stepZ
              T1.highTest_1
              (stepX
                T1.highTest_2
                (stepY
                  T1.highTest_3
                  (stepY
                    T1.highTest_4
                    (stepY
                      T1.highTest_5
                      (stepX
                        T1.highTest_6
                        T1.highTest_7))))))
            (stepY
              T1.highTest_8
              (stepX
                (stepY
                  T0.highTest_4
                  (stepZ
                    (stepY
                      T0.highTest_5
                      (stepY
                        T1.highTest_9
                        T1.highTest_10))
                    (stepY
                      T0.highTest_6
                      (stepX
                        T0.highTest_7
                        (stepY
                          T0.highTest_8
                          T1.highTest_11)))))
                (stepY
                  T1.highTest_12
                  (stepY
                    T1.highTest_13
                    (stepY
                      T1.highTest_14
                      T1.highTest_15))))))
          (stepX
            T0.highTest_9
            T1.highTest_16)))))

theorem lowTest_cover : Covers lowTest whole whole whole :=
  (stepZ
    T6.lowTest_0
    (stepY
      T6.lowTest_1
      (stepX
        T2.lowTest_0
        (stepZ
          (stepZ
            (stepX
              T2.lowTest_1
              (stepX
                T3.lowTest_0
                (stepX
                  T4.lowTest_0
                  (stepX
                    T5.lowTest_0
                    T6.lowTest_2))))
            (stepY
              T6.lowTest_3
              (stepX
                T2.lowTest_2
                (stepX
                  (stepX
                    T2.lowTest_3
                    T3.lowTest_1)
                  (stepX
                    (stepX
                      T3.lowTest_2
                      T4.lowTest_1)
                    (stepX
                      (stepX
                        T4.lowTest_2
                        T5.lowTest_1)
                      (stepX
                        T5.lowTest_2
                        (stepX
                          T5.lowTest_3
                          T6.lowTest_4))))))))
          (stepX
            T2.lowTest_4
            T2.lowTest_5)))))

theorem mediumTest_cover : Covers (Cube mediumTest) whole whole whole :=
  (stepZ
    T9.mediumTest_0
    (stepY
      T9.mediumTest_1
      (stepX
        T0.mediumTest_0
        (stepY
          (stepX
            T0.mediumTest_1
            T9.mediumTest_2)
          (stepZ
            (stepX
              T0.mediumTest_2
              (stepX
                (stepZ
                  T11.mediumTest_0
                  (stepY
                    T0.mediumTest_3
                    (stepY
                      T7.mediumTest_0
                      (stepX
                        T0.mediumTest_4
                        (stepY
                          T8.mediumTest_0
                          (stepY
                            T8.mediumTest_1
                            (stepZ
                              T8.mediumTest_2
                              T8.mediumTest_3)))))))
                (stepZ
                  (stepX
                    T10.mediumTest_0
                    T9.mediumTest_3)
                  (stepX
                    (stepZ
                      (stepY
                        T8.mediumTest_4
                        T10.mediumTest_1)
                      (stepZ
                        T10.mediumTest_2
                        T0.mediumTest_5))
                    T9.mediumTest_4))))
            (stepX
              T0.mediumTest_6
              T0.mediumTest_7))))))

#print axioms highTest_cover
#print axioms lowTest_cover
#print axioms mediumTest_cover
end RA18.Fourth.Spin.Sharp
