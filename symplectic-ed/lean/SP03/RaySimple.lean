module
public import SP03.RayExchange

/-! Simplicity in the scale variable follows by differentiating with respect to the level. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Ray
open Matrix Gauge.Plane.Pole

open Polynomial
open scoped Polynomial.Bivariate
attribute [local instance 2000] HahnSeries.instAlgebra
variable {m : ℕ} {D : ComplexMat m} {s : F} {h : ℂ} {P : ℂ[X][Y]}

def E := differentiate 1 0

theorem chain (P : ℂ[X][Y]) (s t : F) :
    E ((sectionAt s P).eval t) =
      E s * (derivative (sectionAt t (Bivariate.swap P))).eval s +
      E t * (derivative (sectionAt s P)).eval t := by
  have step (p q : ℂ[X][Y])
      (a : E ((sectionAt s p).eval t) =
        E s * (derivative (sectionAt t (Bivariate.swap p))).eval s +
        E t * (derivative (sectionAt s p)).eval t)
      (b : E ((sectionAt s q).eval t) =
        E s * (derivative (sectionAt t (Bivariate.swap q))).eval s +
        E t * (derivative (sectionAt s q)).eval t) :
      E ((sectionAt s (p*q)).eval t) =
        E s * (derivative (sectionAt t (Bivariate.swap (p*q)))).eval s +
        E t * (derivative (sectionAt s (p*q))).eval t := by
    have g (x : F) (u v : ℂ[X][Y]) :
        sectionAt x (u*v) = sectionAt x u * sectionAt x v := Polynomial.map_mul _
    rw [g,eval_mul,Derivation.leibniz,a,b,map_mul,g,derivative_mul,derivative_mul]
    simp only [eval_add,eval_mul,exchange,smul_eq_mul]
    ring
  have x : E ((sectionAt s Y).eval t) =
        E s * (derivative (sectionAt t (Bivariate.swap Y))).eval s +
        E t * (derivative (sectionAt s Y)).eval t := by
    simp [Bivariate.swap_Y,sectionAt]
  induction P using Polynomial.induction_on with
  | add p q a b =>
    unfold sectionAt at *
    rw [Polynomial.map_add,eval_add,map_add,a,b,map_add,Polynomial.map_add,map_add,map_add,
      eval_add,eval_add]
    ring
  | monomial n c ih => rw [pow_succ,← mul_assoc]; exact step _ _ ih x
  | C p =>
    have w : E ((sectionAt s (C X)).eval t) =
        E s * (derivative (sectionAt t (Bivariate.swap (C X)))).eval s +
        E t * (derivative (sectionAt s (C X))).eval t := by
      simp [Bivariate.swap_X,sectionAt]
    induction p using Polynomial.induction_on with
    | C c =>
      have u : E (algebraMap ℂ F c)=0 := by
        change differentiate 1 0 (HahnSeries.C c)=0
        rw [diff_C,zero_apply,map_zero]
      simp [sectionAt,Bivariate.swap_C_C,u]
    | add p q a b =>
      unfold sectionAt at *
      rw [map_add,Polynomial.map_add,eval_add,map_add,a,b,map_add,Polynomial.map_add,map_add,map_add,
        eval_add,eval_add]
      ring
    | monomial n c ih => rw [pow_succ,← mul_assoc,map_mul]; exact step _ _ ih w


theorem level_simple (a : AlgebraicIndependent ℚ (flat D)) (b : Realizes D P)
    (k : (levelPoly P h).IsRoot s) : (derivative (levelPoly P h)).eval s ≠ 0 := by
  obtain ⟨φ,w⟩ := specialize_line a (root_trans a b k)
  have q := b (root_trans a b k) w
  have c : (sectionAt s P).Separable := by rw [q]; exact (eliminant_separable m).map
  have y := k
  rw [IsRoot.def,level_at] at y
  have n := c.aeval_derivative_ne_zero (show aeval (parameter+HahnSeries.C h*s^2) (sectionAt s P)=0 by
    rw [coe_aeval_eq_eval,y])
  rw [coe_aeval_eq_eval] at n
  intro z
  rw [IsRoot.def,levelPoly,exchange] at k
  have f := chain (shift P h) s parameter
  have u : E parameter=parameter := by rw [E,diff_parameter,map_one,one_mul]
  rw [k,map_zero,← show levelPoly P h=sectionAt parameter (Bivariate.swap (shift P h)) from rfl,
    z,mul_zero,zero_add,u,shift_image,derivative_comp,map_add,derivative_X,derivative_C,
    add_zero,one_mul,eval_comp,eval_add,eval_X,eval_C] at f
  exact mul_ne_zero nonzero n f.symm

theorem level_separable (a : AlgebraicIndependent ℚ (flat D)) (b : Realizes D P)
    (h : ℂ) : (levelPoly P h).Separable := by
  let := algebraically_closed
  apply (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed F F _ _).mpr
  intro s
  rw [coe_aeval_eq_eval]
  exact or_iff_not_imp_left.mpr (fun k => level_simple a b (not_not.mp k))

theorem level_ne (a : AlgebraicIndependent ℚ (flat D)) (b : Realizes D P)
    (h : ℂ) : levelPoly P h≠0 := by
  intro z
  apply level_ne_constant a b h 0
  rw [z,eval_zero]

theorem scale_roots (a : AlgebraicIndependent ℚ (flat D)) (b : Realizes D P)
    (h : ℂ) : Nonempty ({s : F // (levelPoly P h).IsRoot s} ≃ Fin (levelPoly P h).natDegree) := by
  classical
  let := algebraically_closed
  let q := levelPoly P h
  have n := level_ne a b h
  have v := (Polynomial.nodup_roots_iff_of_splits n (IsAlgClosed.splits _)).mpr
    (level_separable a b h)
  have w : q.roots.toFinset.card=q.natDegree :=
    (Multiset.toFinset_card_of_nodup v).trans (IsAlgClosed.splits q).natDegree_eq_card_roots.symm
  let e : {s : F // q.IsRoot s} ≃ ↥(q.roots.toFinset) :=
    Equiv.subtypeEquivRight fun s => ((Multiset.mem_toFinset).trans (Polynomial.mem_roots n)).symm
  exact ⟨e.trans (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,w]))⟩

end SP03.Series.Ray
end
