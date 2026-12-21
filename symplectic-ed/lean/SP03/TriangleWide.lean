module
public import SP03.TriangleTriple

/-! Recovery and signs on the larger supports. -/
@[expose] public section
noncomputable section
namespace SP03.Triple.Triangle
open Matrix PrimeFiber PrimeLift


namespace Config
variable {A : Type} [AddCommGroup A] {H : Config A} {x y : Xs ℂ} {c : Factors A ℂ}
    {d : D} {X : ComplexMat 3}

theorem output (H : Config A) (e : E) (i j : A) :
    H.lab e i + H.lab (l e) j = H.lab (r e) (i+j) := by
  simpa only [(cyc e).2.1,(cyc e).2.2.2] using H.law (r e) i j

theorem term (t : H.on x) (e : E) (a b : C) (h : H.lab e (H.idx a)=a)
    (n : ℂ) : (if H.chart.allow (l e) b then n*H.tri x (H.chart.col e a b) else 0) =
      H.amp x e (H.idx a+H.g) / H.norm x * (n * prod x e a b) := by
  simp only [chart,decide_eq_true_eq]
  split
  next v =>
    rw [cyclic,add_right_comm (H.idx a) H.g,H.simp4,prod]
    unfold amp
    rw [← H.output,h,v]
    ring
  next v =>
    have z := not_ne_iff.mp (fun r => v ((t (l e) b).mp r))
    rw [prod,z,zero_mul,mul_zero,mul_zero]

theorem valid (k : AlgebraicIndependent ℚ d) (h : critical (diagonal d) X)
    (ok : good H.chart) (t : H.on (coord d X)) (b : H.rule (coord d X) c) :
    Valid H.chart (H.data d c) (Sum.elim (diagOf X) (H.tri (coord d X))) := by
  refine allowed_valid k h ok rfl _ ?_ (sq t b _ _)
  intro e a q p
  have r : H.lab e (H.idx a)=a := of_decide_eq_true p
  simp only [line,data,Sum.elim_inl,Sum.elim_inr,term t e a _ r,← Finset.mul_sum]
  have z := edge k h e a q
  rw [Matrix.mulVec,dotProduct] at z
  have u := b e (H.idx a)
  rw [show H.amp (coord d X) e (H.idx a)=_ from congrArg (coord d X e) r] at u
  rw [← (div_eq_iff t.norm).mpr u]
  field_simp [t.norm]
  linear_combination H.amp (coord d X) e (H.idx a+H.g)*z

theorem sq_eq (t : H.on x) (v : H.on y) (b : H.rule x c) (f : H.rule y c)
    (e : H.tri x=H.tri y) (i j) : H.amp x i j ^ 2=H.amp y i j ^ 2 := by
  unfold amp; rw [← sq t b 0 0,← sq v f 0 0,e]

theorem unique (t : H.on x) (v : H.on y) (e : H.tri x=H.tri y)
    (a : ∀ i, H.amp x 0 i=H.amp y 0 i) (b : H.amp x 1 0=H.amp y 1 0) : x=y := by
  have n : H.norm x=H.norm y := by rw [norm,norm,a,a]
  have w (i j : A) := congrFun e (i,j)
  simp only [tri,n,a,div_left_inj₀ v.norm] at w
  have g (i : A) : H.amp x 2 i=H.amp y 2 i := by
    have u := w (i+H.g) 0
    rw [add_zero,H.simp4,b] at u
    exact mul_left_cancel₀ (mul_ne_zero (v.nz _ _) (v.nz _ _)) u
  have p (i : A) : H.amp x 1 i=H.amp y 1 i := by
    have u := w 0 i
    rw [g] at u
    exact mul_left_cancel₀ (v.nz _ _) (mul_right_cancel₀ (v.nz _ _) u)
  have m (i : E) (j : A) : H.amp x i j=H.amp y i j := by
    fin_cases i; exact a j; exact p j; exact g j
  funext i j
  by_cases z : H.lab i (H.idx j)=j
  · simpa only [amp,z] using m i (H.idx j)
  rw [not_ne_iff.mp (fun r => z ((t _ _).mp r)),not_ne_iff.mp (fun r => z ((v _ _).mp r))]

end Config

end SP03.Triple.Triangle
