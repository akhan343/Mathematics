module
public import RA18.SpinBlendSign0
public import RA18.SpinBlendSign1
public import RA18.SpinBlendSign2
public import RA18.SpinBlendSign3
public import RA18.SpinBlendSign4
public import RA18.SpinBlendSign5
public import RA18.SpinBlendSign6
public import RA18.SpinBlendSign7
public import RA18.SpinBlendSign8
public import RA18.SpinBlendSign9
public import RA18.SpinBlendSign10
@[expose] public section
/-! Verify the cover of the cube in each variance regime. -/
noncomputable section
namespace RA18.Fourth.Spin.Blend
open Box
set_option maxHeartbeats 20000000
set_option maxRecDepth 26000

theorem hiTest_cover : Covers (Cube hiTest) whole whole whole :=
  (stepX
    (stepZ
      T0.hiTest_0
      T0.hiTest_1)
    (stepZ
      T1.hiTest_0
      (stepX
        (stepZ
          (stepY
            T0.hiTest_2
            T0.hiTest_3)
          T0.hiTest_4)
        (stepZ
          (stepY
            (stepZ
              T1.hiTest_1
              T1.hiTest_2)
            (stepZ
              (stepY
                T1.hiTest_3
                (stepX
                  T1.hiTest_4
                  (stepY
                    T1.hiTest_5
                    (stepY
                      T1.hiTest_6
                      (stepX
                        T1.hiTest_7
                        T1.hiTest_8)))))
              (stepY
                T1.hiTest_9
                (stepX
                  (stepY
                    T1.hiTest_10
                    (stepY
                      T1.hiTest_11
                      (stepY
                        T1.hiTest_12
                        T1.hiTest_13)))
                  (stepY
                    T1.hiTest_14
                    (stepY
                      T1.hiTest_15
                      (stepX
                        (stepY
                          T1.hiTest_16
                          T1.hiTest_17)
                        T1.hiTest_18)))))))
          (stepX
            T0.hiTest_5
            T1.hiTest_19)))))

theorem loTest_cover : Covers (Cube loTest) whole whole whole :=
  (stepX
    T2.loTest_0
    (stepZ
      (stepZ
        T10.loTest_0
        (stepX
          T0.loTest_0
          (stepX
            T3.loTest_0
            (stepX
              T7.loTest_0
              (stepZ
                T10.loTest_1
                T10.loTest_2)))))
      (stepY
        (stepZ
          T10.loTest_3
          T9.loTest_0)
        (stepZ
          (stepX
            T0.loTest_1
            (stepX
              (stepZ
                (stepY
                  T0.loTest_2
                  (stepY
                    T2.loTest_1
                    (stepY
                      T3.loTest_1
                      (stepZ
                        T4.loTest_0
                        (stepX
                          T2.loTest_2
                          (stepY
                            T3.loTest_2
                            (stepY
                              (stepX
                                T2.loTest_3
                                (stepX
                                  T3.loTest_3
                                  T4.loTest_1))
                              (stepX
                                T3.loTest_4
                                (stepX
                                  T3.loTest_5
                                  (stepX
                                    T3.loTest_6
                                    (stepY
                                      T4.loTest_2
                                      T4.loTest_3)))))))))))
                (stepY
                  T0.loTest_3
                  (stepY
                    T2.loTest_4
                    (stepX
                      T2.loTest_5
                      (stepY
                        T3.loTest_7
                        (stepY
                          T3.loTest_8
                          (stepY
                            (stepX
                              T2.loTest_6
                              (stepZ
                                (stepX
                                  T3.loTest_9
                                  (stepX
                                    T3.loTest_10
                                    T4.loTest_4))
                                T2.loTest_7))
                            (stepY
                              (stepX
                                T2.loTest_8
                                (stepX
                                  T3.loTest_11
                                  (stepX
                                    T3.loTest_12
                                    (stepX
                                      T3.loTest_13
                                      T4.loTest_5))))
                              T3.loTest_14))))))))
              (stepX
                (stepZ
                  (stepX
                    (stepX
                      (stepY
                        T0.loTest_4
                        (stepY
                          T3.loTest_15
                          (stepY
                            T4.loTest_6
                            (stepY
                              T5.loTest_0
                              (stepZ
                                T5.loTest_1
                                (stepZ
                                  T5.loTest_2
                                  (stepY
                                    T5.loTest_3
                                    (stepX
                                      T4.loTest_7
                                      T5.loTest_4))))))))
                      (stepY
                        T2.loTest_9
                        (stepZ
                          T6.loTest_0
                          (stepY
                            T3.loTest_16
                            (stepY
                              T5.loTest_5
                              (stepY
                                T6.loTest_1
                                (stepY
                                  T6.loTest_2
                                  (stepX
                                    (stepX
                                      T5.loTest_6
                                      T6.loTest_3)
                                    T6.loTest_4))))))))
                    (stepX
                      (stepY
                        T3.loTest_17
                        (stepY
                          T5.loTest_7
                          (stepZ
                            T7.loTest_1
                            (stepY
                              T6.loTest_5
                              (stepY
                                T7.loTest_2
                                (stepX
                                  (stepX
                                    (stepY
                                      T6.loTest_6
                                      T6.loTest_7)
                                    T7.loTest_3)
                                  T7.loTest_4))))))
                      T8.loTest_0))
                  (stepY
                    T3.loTest_18
                    (stepX
                      (stepY
                        T3.loTest_19
                        (stepY
                          T5.loTest_8
                          (stepZ
                            (stepY
                              (stepX
                                T5.loTest_9
                                (stepX
                                  T5.loTest_10
                                  T6.loTest_8))
                              (stepX
                                (stepX
                                  (stepY
                                    T4.loTest_8
                                    T4.loTest_9)
                                  (stepY
                                    T5.loTest_11
                                    T5.loTest_12))
                                (stepX
                                  (stepY
                                    T5.loTest_13
                                    T5.loTest_14)
                                  T6.loTest_9)))
                            (stepX
                              T3.loTest_20
                              T4.loTest_10))))
                      (stepY
                        T5.loTest_15
                        (stepX
                          (stepY
                            T6.loTest_10
                            (stepY
                              T6.loTest_11
                              (stepX
                                T6.loTest_12
                                T7.loTest_5)))
                          (stepX
                            (stepX
                              T7.loTest_6
                              T8.loTest_1)
                            T8.loTest_2))))))
                (stepX
                  (stepZ
                    (stepX
                      (stepX
                        T8.loTest_3
                        T9.loTest_1)
                      T9.loTest_2)
                    T8.loTest_4)
                  T10.loTest_4))))
          (stepX
            T0.loTest_5
            T2.loTest_10)))))

theorem cube (x p l n : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hl : 0 ≤ l) (hl' : l ≤ 1) (hn : 0 ≤ n) (hn' : n ≤ 1) :
  let L := 3*l
  let m := L*p
  let y := m*(1-x)/6
  let N := L^2+(6-L)*(L-m)*n
  Tests x y m L N :=
  ⟨close hiTest_cover x p l hx hx' hp hp' hl hl' n hn hn',
   close loTest_cover x p l hx hx' hp hp' hl hl' n hn hn'⟩

#print axioms cube
end RA18.Fourth.Spin.Blend
