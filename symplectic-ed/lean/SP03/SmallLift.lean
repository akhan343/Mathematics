module
public import SP03.SmallDerivative

/-! Exact Hahn lifts, including uniqueness among series with arbitrary rational support. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Small
open Matrix Pencil
variable {m : ℕ} {X Y : Mat m F} {U Z W : ComplexMat m} {q : ℚ} {e : ℂ}

def initial (q : ℚ) (X : Mat m F) (Z : ComplexMat m) := low q X ∧ part q X = Z

namespace initial
theorem const (U : ComplexMat m) : initial 0 (datum U) U := ⟨datum_low U,part_data U⟩
theorem one : initial 0 (1 : Mat m F) 1 := by rw [← data_one]; exact const _
theorem plus (x : initial q X Z) (y : initial q Y W) : initial q (X+Y) (Z+W) :=
  ⟨x.1.add y.1,by rw [part_add,x.2,y.2]⟩
theorem sub (x : initial q X Z) (y : initial q Y W) : initial q (X-Y) (Z-W) :=
  ⟨x.1.sub y.1,by rw [part_sub,x.2,y.2]⟩
theorem adj (x : initial q X Z) : initial q (sharp X) (sharp Z) :=
  ⟨x.1.adj,by rw [part_adj x.1,x.2]⟩
theorem rotate (x : initial q X Z) : initial q (rot X) (rot Z) := by
  have h := part_flip x.1
  rw [x.2] at h
  refine ⟨x.1.flip.neg,?_⟩
  unfold rot
  rw [← zero_sub,part_sub,part_zero,h,zero_sub]
theorem right (x : initial q X Z) (y : initial 0 Y W) : initial q (X*Y) (Z*W) :=
  ⟨x.1.right y.1,by rw [right_part x.1 y.1,x.2,y.2]⟩
theorem left (x : initial 0 X Z) (y : initial q Y W) : initial q (X*Y) (Z*W) :=
  ⟨x.1.left y.1,by rw [left_part x.1 y.1,x.2,y.2]⟩
theorem br (x : initial q X Z) (y : initial 0 Y W) : initial q (bracket X Y) (bracket Z W) :=
  (x.adj.right y).sub (y.adj.left x)
theorem bl (x : initial 0 X Z) (y : initial q Y W) : initial q (bracket X Y) (bracket Z W) :=
  (x.adj.left y).sub (y.adj.right x)
theorem twice (x : initial q X Z) : initial q (boost X) (boost Z) := x.plus x
theorem even' (x : initial q X Z) : initial q (even X) (even Z) := x.plus x.rotate
theorem odd' (x : initial q X Z) : initial q (odd X) (odd Z) := x.sub x.rotate
theorem drop (x : initial q X Z) : initial q (parameter • X) 0 :=
  ⟨x.1.scaled,x.1.drops⟩
end initial

def problem (U : ComplexMat m) := eqn parameter (datum U)

theorem residue (x : over Z X) : over (leadingEq U Z) (problem U X) := by
  have a : initial 0 X Z := x
  have b := a.br (initial.const U)
  have h := ((((a.adj.right a).sub initial.one).plus
    (a.br a.rotate).twice).plus b.even').plus b.odd'.drop
  rw [add_zero] at h
  exact h

theorem slope (x : over Z X) (y : over Z Y) (l : low q (X-Y)) :
    part q (problem U X - problem U Y) = diff U Z (part q (X-Y)) := by
  have a : initial 0 X Z := x
  have b : initial 0 Y Z := y
  have c : initial q (X-Y) (part q (X-Y)) := ⟨l,rfl⟩
  have d := c.br (initial.const U)
  have h := ((((c.adj.right a).plus (b.adj.left c)).plus
    ((c.br a.rotate).plus (b.bl c.rotate)).twice).plus d.even').plus d.odd'.drop
  rw [add_zero] at h
  have f : problem U X - problem U Y =
      (sharp (X-Y)*X+sharp Y*(X-Y)) +
        boost (bracket (X-Y) (rot X) + bracket Y (rot (X-Y))) +
        even (bracket (X-Y) (datum U)) + parameter • odd (bracket (X-Y) (datum U)) := by
    have k (A B : Mat m F) : parameter • (A-B) = parameter • A - parameter • B := scale_sub _ _
    simp only [problem,eqn,leadingEq,gramErr,boost,even,odd,bracket,rot_sub,sharp_sub,
      Matrix.mul_sub,Matrix.sub_mul,k]
    abel
  rw [f]
  exact h.2

theorem simple (s : e*e=1) (p : Split (proj e U)) (h : height (proj e U) Z) :
    SimpleAt (problem U) Z (diff U Z) := by
  have k := (height_iff (hrot s p (proj_rot s _) h)).mpr h
  exact ⟨fun _ x => k ▸ residue (U:=U) x,fun _ _ x y _ _ l => slope x y l,regular s p h⟩

theorem lift (s : e*e=1) (a : AlgebraicIndependent ℚ (flat U))
    (h : height (proj e U) Z) :
    ∃! X : Mat m F, over Z X ∧ critical (scale (datum U)) (flipJ X) := by
  have k := (simple s (projected_split s a) h).lift
  simpa only [problem,equation_iff nonzero,scale] using k

end SP03.Series.Small
end
