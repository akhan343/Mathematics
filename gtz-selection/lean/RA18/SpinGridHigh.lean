module
public import RA18.SpinMaps
public import RA18.SpinStart
public import RA18.SpinHigh
@[expose] public section
/-! Kernel checks of all coefficients on the final dyadic boxes. -/
noncomputable section
namespace RA18.Fourth.Spin
open Box Cell
set_option maxHeartbeats 20000000
set_option maxRecDepth 24000

private theorem branch2 (A D : Pack)
    (q0 : ∀ i j k r, 0 < scale t0_1 t0_1 t0_2 (D i) j k r)
    (q1 : ∀ i j k r, 0 < scale t0_2 t0_1 t1_2 (A i) j k r)
    (q2 : ∀ i j k r, 0 < scale t2_4 t0_1 t2_4 (A i) j k r)
    (q3 : ∀ i j k r, 0 < scale t3_4 t0_1 t2_4 (D i) j k r)
    (q4 : ∀ i j k r, 0 < scale t2_4 t0_1 t3_4 (A i) j k r)
    (q5 : ∀ i j k r, 0 < scale t3_4 t0_1 t3_4 (D i) j k r) : Choose A D :=
  Box.close A D (Box.forkZ
    (boxR act0_1 act0_1 act0_2 q0)
    (Box.forkX
      (boxL act0_2 act0_1 act1_2 q1)
      (Box.forkZ
        (Box.forkX
          (boxL act2_4 act0_1 act2_4 q2)
          (boxR act3_4 act0_1 act2_4 q3))
        (Box.forkX
          (boxL act2_4 act0_1 act3_4 q4)
          (boxR act3_4 act0_1 act3_4 q5)))))

private theorem leaf2_0 : ∀ i j k r, 0 < scale t0_1 t0_1 t0_2 (High.tables i) j k r := by
  decide +kernel

private theorem leaf2_1 : ∀ i j k r, 0 < scale t0_2 t0_1 t1_2 (Start.tables i) j k r := by
  decide +kernel

private theorem leaf2_2 : ∀ i j k r, 0 < scale t2_4 t0_1 t2_4 (Start.tables i) j k r := by
  decide +kernel

private theorem leaf2_3 : ∀ i j k r, 0 < scale t3_4 t0_1 t2_4 (High.tables i) j k r := by
  decide +kernel

private theorem leaf2_4 : ∀ i j k r, 0 < scale t2_4 t0_1 t3_4 (Start.tables i) j k r := by
  decide +kernel

private theorem leaf2_5 : ∀ i j k r, 0 < scale t3_4 t0_1 t3_4 (High.tables i) j k r := by
  decide +kernel

theorem data2 : Choose Start.tables High.tables :=
  branch2 _ _
    leaf2_0 leaf2_1 leaf2_2 leaf2_3 leaf2_4 leaf2_5

end RA18.Fourth.Spin
