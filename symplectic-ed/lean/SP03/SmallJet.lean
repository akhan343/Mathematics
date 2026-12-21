module
public import SP03.SmallCone

/-! The initial equations of the secant between two solutions in one chart. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Small
open Matrix
variable {m : ℕ} {U Z H : ComplexMat m} {X Y : Mat m F} {k l : F}
  {c d e : ℂ} {q : ℚ}

structure Jet (U Z H : ComplexMat m) (c d : ℂ) : Prop where
  gram : sharp H * Z + sharp Z * H = c • (1 : ComplexMat m)
  polar : bracket H (rot Z) + bracket Z (rot H) + d • bracket Z U = 0
  linear : even (bracket H U)=0

structure Tangent (U Z H : ComplexMat m) (c d : ℂ) : Prop where
  right : Jet U Z H c d
  left : Jet Uᵀ Zᵀ Hᵀ c d

theorem br_sub {K : Type} [Field K] (A B C : Mat m K) :
    bracket (A-B) C = bracket A C - bracket B C := by
  simp only [bracket,sharp_sub,Matrix.mul_sub,Matrix.sub_mul]; abel

theorem polar_sub {K : Type} [Field K] {A B V : Mat m K} {a b x y : K}
    (s : Side V A a x) (t : Side V B b y) :
    bracket (A-B) (rot A) + bracket B (rot (A-B)) + (x-y) • bracket B V +
      x • bracket (A-B) V = 0 := by
  have u : bracket B (rot (A-B))=bracket B (rot A)-bracket B (rot B) := by
    simp only [rot_sub,bracket,sharp_sub,Matrix.mul_sub,Matrix.sub_mul]; abel
  rw [u,br_sub,br_sub,sub_smul,smul_sub,← base,← base,
    eq_neg_of_add_eq_zero_left s.polar,eq_neg_of_add_eq_zero_left t.polar]
  abel

theorem side_jet (r : Side (datum U) X (square*k*k) (square*k))
    (s : Side (datum U) Y (square*l*l) (square*l))
    (x : initial 0 X Z) (y : initial 0 Y Z) (i : At 0 k c) (j : At 0 l d)
    (h : initial q (X-Y) H) (a : At q (square*(k-l)) e) :
    Jet U Z H (e*(c+d)) e := by
  have v := At.twice.times i
  rw [add_zero,one_mul,← square] at v
  have b := h.br (initial.const U)
  have f := (v.early (by norm_num : (0:ℚ)<2)).left b
  rw [zero_smul] at f
  have g := a.times (i.plus j)
  rw [add_zero,show square*(k-l)*(k+l) = square*k*k-square*l*l by ring] at g
  refine ⟨?_,?_,?_⟩
  · have w := ((h.adj.right x).plus (y.adj.left h)).2
    have z : sharp (X-Y)*X + sharp Y*(X-Y) = (square*k*k-square*l*l) • (1 : Mat m F) := by
      rw [sharp_sub,Matrix.sub_mul,Matrix.mul_sub,sub_add_sub_cancel,r.gram,s.gram]
      ext i j; simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,sub_mul]
    rw [z,(g.right initial.one).2] at w
    exact w.symm
  · rw [mul_sub] at a
    have w := ((((h.br x.rotate).plus (y.bl h.rotate)).plus
      (a.right (y.br (initial.const U)))).plus f).2
    rw [polar_sub r s,part_zero,add_zero] at w
    exact w.symm
  have w := b.even'.2
  have z : even (bracket (X-Y) (datum U)) = 0 := by
    rw [br_sub,even,rot_sub,show ∀ A B : Mat m F, A-B+(rot A-rot B)=even A-even B by
      intros; unfold even; abel,r.linear,s.linear,sub_zero]
  rw [z,part_zero] at w
  exact w.symm

theorem tangent (r : Branch U X k) (s : Branch U Y l)
    (x : initial 0 X Z) (y : initial 0 Y Z) (i : At 0 k c) (j : At 0 l d)
    (h : initial q (X-Y) H) (a : At q (square*(k-l)) e) :
    Tangent U Z H (e*(c+d)) e := by
  have t : initial q (Xᵀ-Yᵀ) Hᵀ := by
    rw [← transpose_sub]
    exact ⟨h.1.tr,by rw [part_transpose,h.2]⟩
  exact ⟨side_jet r.right s.right x y i j h a,
    side_jet (U:=Uᵀ) r.left s.left x.transp y.transp i j t a⟩

end SP03.Series.Small
end
