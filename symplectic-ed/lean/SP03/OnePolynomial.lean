module
public import SP03.RegularOpen
public import Mathlib.FieldTheory.Separable
public import Mathlib.Tactic.ComputeDegree

/-! A scalar quartic at rank one. Algebraic derivations establish its
separability and the absence of forbidden roots at independent data. -/
@[expose] public section
noncomputable section
namespace SP03.RankOne
open Polynomial Matrix

def l : Idx 1 := .inl 0
def r : Idx 1 := .inr 0
def delta (U : ComplexMat 1) := U l l * U r r - U l r * U r l
def energy (U : ComplexMat 1) := U l l ^ 2 + U l r ^ 2 + U r l ^ 2 + U r r ^ 2
def poly (U : ComplexMat 1) : ℂ[X] :=
  X^4 - C (2 + delta U) * X^2 - C (energy U) * X + C (1 - delta U)

theorem poly_degree (U : ComplexMat 1) : (poly U).natDegree = 4 := by
  unfold poly
  compute_degree!

theorem poly_ne (U : ComplexMat 1) : poly U ≠ 0 := by
  intro h
  have e := poly_degree U
  simp [h] at e

theorem poly_eval (U : ComplexMat 1) (t : ℂ) : (poly U).eval t =
    t^4 - (2 + delta U)*t^2 - energy U*t + (1 - delta U) := by simp [poly]

theorem deriv_eval (U : ComplexMat 1) (t : ℂ) : (derivative (poly U)).eval t =
    4*t^3 - (2 + delta U)*2*t - energy U := by
  simp [poly]
  ring

variable {U : ComplexMat 1}

theorem varying (f : freeData (flat U)) :
    ∃ D : Derivation ℚ ℂ ℂ, D (delta U) = 0 ∧ D (energy U) ≠ 0 := by
  obtain ⟨A,hA⟩ := f (fun i => if i = (l,l) then 1 else 0)
  have ha : A (U l l) = 1 := by simpa [flat] using hA (l,l)
  have hd : A (U r r) = 0 := by simpa [flat,l,r] using hA (r,r)
  have h : U l l ^ 2 ≠ U r r ^ 2 := by
    intro e
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ e with e|e
    · rw [e,hd] at ha
      exact zero_ne_one ha
    · rw [e,map_neg,hd,neg_zero] at ha
      exact zero_ne_one ha
  obtain ⟨D,hD⟩ := f (fun i => if i = (l,l) then U l l else if i = (r,r) then -U r r else 0)
  have a : D (U l l) = U l l := by simpa [flat] using hD (l,l)
  have b : D (U l r) = 0 := by simpa [flat,l,r] using hD (l,r)
  have c : D (U r l) = 0 := by simpa [flat,l,r] using hD (r,l)
  have d : D (U r r) = -U r r := by simpa [flat,l,r] using hD (r,r)
  refine ⟨D,?_,?_⟩
  · simp only [delta,map_sub,Derivation.leibniz,a,b,c,d,smul_eq_mul]
    ring
  · have e : D (energy U) = 2*(U l l ^ 2 - U r r ^ 2) := by
      simp only [energy,map_add,pow_two,Derivation.leibniz,a,b,c,d,smul_eq_mul]
      ring
    rw [e]
    exact mul_ne_zero (by norm_num) (sub_ne_zero.mpr h)

theorem at_root (D : Derivation ℚ ℂ ℂ) (h : D (delta U) = 0)
    {t : ℂ} (e : (poly U).eval t = 0) :
    (derivative (poly U)).eval t * D t = t * D (energy U) := by
  rw [poly_eval] at e
  have p := congrArg D e
  have two : D 2 = 0 := by rw [show (2:ℂ) = 1+1 by norm_num,map_add]; simp
  simp only [map_add,map_sub,Derivation.leibniz,Derivation.leibniz_pow,h,two,
    Derivation.map_one_eq_zero,map_zero,smul_eq_mul,nsmul_eq_mul] at p
  rw [deriv_eval]
  norm_num at p
  linear_combination p

theorem poly_separable (f : freeData (flat U)) : (poly U).Separable := by
  obtain ⟨D,h,k⟩ := varying f
  rw [separable_def,isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ]
  intro t
  change (poly U).eval t ≠ 0 ∨ (derivative (poly U)).eval t ≠ 0
  by_contra! bad
  have a := at_root D h bad.1
  rw [bad.2,zero_mul] at a
  have z := (mul_eq_zero.mp a.symm).resolve_right k
  have e := bad.2
  simp [z,deriv_eval] at e
  exact k (by rw [e,map_zero])

theorem no_exception (f : freeData (flat U)) {t : ℂ} (e : (poly U).eval t = 0) :
    1 - t^2 ≠ 0 := by
  obtain ⟨D,h,k⟩ := varying f
  intro bad
  have sq : t^2 = 1 := (sub_eq_zero.mp bad).symm
  have ne : t ≠ 0 := by intro ht; simp [ht] at sq
  have dt : D t = 0 := by
    have p := congrArg D sq
    rw [pow_two,Derivation.leibniz,smul_eq_mul,Derivation.map_one_eq_zero] at p
    exact (mul_eq_zero.mp (add_self_eq_zero.mp p)).resolve_left ne
  have a := at_root D h e
  rw [dt,mul_zero] at a
  exact mul_ne_zero ne k a.symm

def scalarEquiv (f : freeData (flat U)) : {t : ℂ // (poly U).eval t = 0} ≃ Fin 4 := by
  classical
  have eq : (poly U).roots.toFinset.card = 4 := by
    rw [Multiset.toFinset_card_of_nodup (nodup_roots (poly_separable f)),
      ← (IsAlgClosed.splits _).natDegree_eq_card_roots, poly_degree]
  refine Equiv.trans (Equiv.subtypeEquiv (Equiv.refl ℂ) ?_) (Finset.equivFinOfCardEq eq)
  intro t
  simp [mem_roots (poly_ne U), IsRoot.def]

end SP03.RankOne
end
