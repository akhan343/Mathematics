module
public import SP03.SmallRegular

/-! First differences of the completed system over the Hahn field. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Small
open Matrix
variable {m : ℕ} {K : Type} [Field K] {U Z : ComplexMat m} {X Y : Mat m F} {q : ℚ}

def delta (X Y : Mat m K) := sharp (X-Y) * rot X + sharp Y * rot (X-Y)

theorem wall_middle (W : Mat m K) : wall W = middle W + sharp (middle W) := by
  rw [wall,middle,sharp_mul,sharp_sharp]
theorem base_middle (W : Mat m K) : base W = middle W - sharp (middle W) := by
  rw [base,bracket,middle,sharp_mul,sharp_sharp]
theorem delta_eq (X Y : Mat m K) : middle X - middle Y = delta X Y := by
  simp only [middle,delta,sharp_sub,rot_sub,Matrix.sub_mul,Matrix.mul_sub]; abel

theorem first_difference (t : K) (V M X Y : Mat m K) :
    complete t V M X - complete t V M Y =
    (sharp (X-Y)*X+sharp Y*(X-Y)) +
      ((delta X Y-sharp (delta X Y)) +
       (fixup M X (bracket (X-Y) V) +
        cm M (cm (delta X Y+sharp (delta X Y)) (odd (bracket Y V))))) +
      t • bracket (X-Y) V := by
  have g : gramErr X - gramErr Y = sharp (X-Y)*X+sharp Y*(X-Y) := by
    simp only [gramErr,sharp_sub,Matrix.sub_mul,Matrix.mul_sub]; abel
  have b : base X-base Y = delta X Y - sharp (delta X Y) := by
    rw [base_middle,base_middle,← delta_eq,sharp_sub]; abel
  have w : wall X-wall Y=delta X Y+sharp (delta X Y) := by
    rw [wall_middle,wall_middle,← delta_eq,sharp_sub]; abel
  have l : bracket X V = bracket (X-Y) V + bracket Y V := by
    simp only [bracket,sharp_sub,Matrix.sub_mul,Matrix.mul_sub]; abel
  have f : fixup M X (bracket Y V) - fixup M Y (bracket Y V) =
      cm M (cm (delta X Y+sharp (delta X Y)) (odd (bracket Y V))) := by
    rw [← w]
    simp only [fixup,cm,Matrix.mul_sub,Matrix.sub_mul]; abel
  rw [complete,complete,raw,raw,← g,← b,← f,l,smul_add,fixup_add]
  abel

theorem mixed_line (x : over Z X) (y : over Z Y) (l : low q (X-Y)) :
    part q (mixed U Z X - mixed U Z Y) = jac U Z (part q (X-Y)) := by
  have a : initial 0 X Z := x
  have b : initial 0 Y Z := y
  have c : initial q (X-Y) (part q (X-Y)) := ⟨l,rfl⟩
  have d := c.br (initial.const U)
  have j : initial q (delta X Y) (dm Z (part q (X-Y))) :=
    (c.adj.right a.rotate).plus (b.adj.left c.rotate)
  have v := initial.const (middle Z)
  have k := (((c.adj.right a).plus (b.adj.left c)).plus ((j.sub j.adj).plus
    ((v.fix a d).plus (v.cmL ((j.plus j.adj).cmR (b.br (initial.const U)).odd'))))).plus d.drop
  rw [add_zero] at k
  rw [mixed,first_difference]
  exact k.2

theorem mixed_zero (h : Stationary U Z) (x : over Z X) : over 0 (mixed U Z X) := by
  have a : initial 0 X Z := x
  have b := a.br (initial.const U)
  have k := ((a.adj.right a).sub initial.one).plus
    (((a.br a.rotate).plus b.drop).plus ((initial.const (middle Z)).fix a b))
  have y : bracket Z (rot Z)=0 := h.zero
  have r : fixup (middle Z) Z (bracket Z U)=0 := by
    rw [fixup,h.left,h.right,cm_zero,eight_eq,smul_zero,zero_add]
  rw [sharp_sp.mp h.sp,sub_self,y,r,zero_add,zero_add,zero_add] at k
  exact k

theorem regular_lift (a : AlgebraicIndependent ℚ (flat U)) (h : Stationary U Z) :
    SimpleAt (mixed U Z) Z (jac U Z) :=
  ⟨fun _ x => mixed_zero h x,fun _ _ x y _ _ l => mixed_line x y l,mixed_regular h a⟩

theorem mixed_lift (a : AlgebraicIndependent ℚ (flat U)) (h : Stationary U Z) :
    ∃! X : Mat m F, over Z X ∧ critical (scale (datum U)) (flipJ X) := by
  obtain ⟨X,⟨x,g⟩,u⟩ := (regular_lift a h).lift
  exact ⟨X,⟨x,(exact_mixed h x).mp g⟩,fun _ k => u _ ⟨k.1,(exact_mixed h k.1).mpr k.2⟩⟩

end SP03.Series.Small
end
