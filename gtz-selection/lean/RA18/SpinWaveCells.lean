module
public import RA18.SpinWaveSign0
public import RA18.SpinWaveSign1
public import RA18.SpinWaveSign2
public import RA18.SpinWaveSign3
public import RA18.SpinWaveSign4
public import RA18.SpinWaveSign5
public import RA18.SpinWaveSign6
public import RA18.SpinWaveSign7
public import RA18.SpinWaveSign8
public import RA18.SpinWaveSign9
public import RA18.SpinWaveSign10
public import RA18.SpinWaveSign11
public import RA18.SpinWaveSign12
public import RA18.SpinWaveSign13
public import RA18.SpinWaveSign14
public import RA18.SpinWaveSign15
public import RA18.SpinWaveSign16
public import RA18.SpinWaveSign17
public import RA18.SpinWaveSign18
public import RA18.SpinWaveSign19
public import RA18.SpinWaveSign20
public import RA18.SpinWaveSign21
public import RA18.SpinWaveSign22
public import RA18.SpinWaveSign23
public import RA18.SpinWaveSign24
public import RA18.SpinWaveSign25
@[expose] public section
/-! Verify the cover of the cube in each variance regime. -/
noncomputable section
namespace RA18.Fourth.Spin.Wave
open Box Blend
set_option maxHeartbeats 20000000
set_option maxRecDepth 26000

theorem band0_cover : Covers band0 whole whole whole :=
  (stepZ
    T1.band0_0
    (stepX
      T0.band0_0
      (stepX
        (stepZ
          T1.band0_1
          T0.band0_1)
        (stepZ
          (stepX
            T1.band0_2
            T1.band0_3)
          (stepX
            T0.band0_2
            T1.band0_4)))))

theorem band1_cover : Covers band1 whole whole whole :=
  (stepZ
    T3.band1_0
    (stepY
      T4.band1_0
      (stepX
        T2.band1_0
        (stepZ
          (stepX
            T2.band1_1
            (stepX
              (stepY
                T2.band1_2
                (stepY
                  T3.band1_1
                  (stepZ
                    T3.band1_2
                    T3.band1_3)))
              (stepZ
                T3.band1_4
                T3.band1_5)))
          (stepX
            T2.band1_3
            (stepX
              T2.band1_4
              T2.band1_5))))))

theorem band2_cover : Covers band2 whole whole whole :=
  (stepZ
    (stepX
      T5.band2_0
      T9.band2_0)
    (stepY
      T8.band2_0
      (stepX
        T5.band2_1
        (stepZ
          (stepZ
            (stepZ
              (stepX
                T5.band2_2
                (stepX
                  T6.band2_0
                  T7.band2_0))
              (stepX
                T5.band2_3
                (stepY
                  T7.band2_1
                  (stepX
                    T6.band2_1
                    (stepX
                      T6.band2_2
                      T7.band2_2)))))
            T6.band2_3)
          T6.band2_4))))

theorem band3_cover : Covers band3 whole whole whole :=
  (stepZ
    (stepX
      (stepY
        T11.band3_0
        (stepZ
          T11.band3_1
          (stepY
            T11.band3_2
            (stepY
              T11.band3_3
              (stepY
                T11.band3_4
                (stepY
                  T11.band3_5
                  (stepZ
                    T11.band3_6
                    (stepX
                      T11.band3_7
                      T12.band3_0))))))))
      (stepZ
        T10.band3_0
        T12.band3_1))
    (stepX
      T12.band3_2
      T10.band3_1))

theorem band4_cover : Covers band4 whole whole whole :=
  (stepZ
    (stepX
      T13.band4_0
      T17.band4_0)
    (stepY
      T19.band4_0
      (stepX
        T13.band4_1
        (stepX
          (stepZ
            T13.band4_2
            T13.band4_3)
          (stepZ
            (stepX
              (stepY
                T13.band4_4
                (stepY
                  T18.band4_0
                  (stepX
                    (stepZ
                      T18.band4_1
                      (stepZ
                        T18.band4_2
                        T13.band4_5))
                    (stepZ
                      T18.band4_3
                      (stepY
                        T18.band4_4
                        (stepY
                          T18.band4_5
                          (stepZ
                            (stepX
                              T18.band4_6
                              T20.band4_0)
                            (stepX
                              T14.band4_0
                              T20.band4_1))))))))
              (stepY
                T17.band4_1
                (stepZ
                  (stepZ
                    (stepX
                      T16.band4_0
                      T17.band4_2)
                    (stepY
                      T16.band4_1
                      (stepX
                        (stepX
                          T20.band4_2
                          T16.band4_2)
                        T15.band4_0)))
                  (stepX
                    T20.band4_3
                    T16.band4_3))))
            T14.band4_1)))))

theorem band5_cover : Covers band5 whole whole whole :=
  (stepZ
    T22.band5_0
    (stepY
      (stepX
        T21.band5_0
        T23.band5_0)
      (stepX
        T21.band5_1
        (stepZ
          (stepX
            T21.band5_2
            (stepX
              (stepZ
                (stepX
                  T25.band5_0
                  T22.band5_1)
                (stepY
                  T21.band5_3
                  (stepY
                    (stepX
                      T21.band5_4
                      T24.band5_0)
                    (stepX
                      (stepY
                        T21.band5_5
                        T25.band5_1)
                      (stepX
                        (stepY
                          (stepX
                            (stepZ
                              (stepY
                                T21.band5_6
                                (stepZ
                                  (stepX
                                    T21.band5_7
                                    T22.band5_2)
                                  T21.band5_8))
                              T21.band5_9)
                            T24.band5_1)
                          (stepZ
                            (stepX
                              (stepZ
                                T25.band5_2
                                T25.band5_3)
                              (stepX
                                (stepY
                                  (stepY
                                    T24.band5_2
                                    (stepX
                                      T25.band5_4
                                      T22.band5_3))
                                  T25.band5_5)
                                T22.band5_4))
                            (stepY
                              T21.band5_10
                              T25.band5_6)))
                        (stepY
                          T24.band5_3
                          (stepZ
                            T22.band5_5
                            (stepZ
                              T24.band5_4
                              (stepZ
                                (stepX
                                  (stepX
                                    T21.band5_11
                                    T24.band5_5)
                                  T24.band5_6)
                                T21.band5_12)))))))))
              (stepZ
                T22.band5_6
                (stepX
                  T24.band5_7
                  T22.band5_7))))
          (stepX
            T21.band5_13
            (stepX
              T21.band5_14
              T21.band5_15))))))

#print axioms band0_cover
#print axioms band1_cover
#print axioms band2_cover
#print axioms band3_cover
#print axioms band4_cover
#print axioms band5_cover
end RA18.Fourth.Spin.Wave
