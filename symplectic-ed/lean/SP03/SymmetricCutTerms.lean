module
public import SP03.SymmetricCutDiagonal

/-! Controlling the coefficients in the quotient algebra during univariate reduction. -/
@[expose] public section
noncomputable section
namespace SP03.QuadSpan
open Matrix MvPolynomial
set_option maxHeartbeats 1200000
variable {ι R : Type} [CommRing R]
variable [Algebra ℂ R]
abbrev push (ι R : Type) [CommRing R] [Algebra ℂ R] :=
  (MvPolynomial.map (algebraMap ℂ R) : S ι ℂ →+* S ι R)

theorem along_map (i : ι) (p : Polynomial ℂ) :
    along i (p.map (algebraMap ℂ R)) = push ι R (along i p) := by
  induction p using Polynomial.induction_on' with
  | add _ _ u v => rw [Polynomial.map_add,map_add,u,v,map_add,map_add]
  | monomial n c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial,Polynomial.map_mul,Polynomial.map_pow,
      Polynomial.map_X,Polynomial.map_C,map_mul,map_pow,map_mul,map_pow,along,along,
      Polynomial.coe_eval₂RingHom,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C,
      Polynomial.eval₂_X,Polynomial.eval₂_C,Polynomial.eval₂_X]
    simp only [push,map_mul,map_pow,map_C,map_X]

theorem eval_point (p : S ι ℂ) (c : ι → ℂ) :
    eval (fun j => algebraMap ℂ R (c j)) (push ι R p) = algebraMap ℂ R (eval c p) := by
  induction p using MvPolynomial.induction_on with
  | C z => simp [push]
  | add _ _ u v => rw [map_add,map_add,u,v,map_add,map_add]
  | mul_X _ i u => rw [map_mul,map_mul,u,map_mul,map_mul]; simp [push]

theorem eval_along (p : Polynomial ℂ) (i : ι) (c : ι → ℂ) :
    eval c (along i p) = p.eval (c i) := by
  induction p using Polynomial.induction_on' with
  | add _ _ u v => rw [map_add,map_add,u,v,Polynomial.eval_add]
  | monomial n z =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,along,
      Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C,Polynomial.eval₂_X]
    simp

theorem lift_map [DecidableEq ι] (i : ι) (f : S ι ℂ) :
    liftVar i (push ι R f) = (liftVar i f).map (push ι R) := by
  induction f using MvPolynomial.induction_on with
  | C z => simp only [push,map_C,liftC,Polynomial.map_C]
  | add _ _ u v => rw [map_add,map_add,u,v,map_add,Polynomial.map_add]
  | mul_X _ j u =>
    rw [map_mul,map_mul,u,map_mul,Polynomial.map_mul]
    simp only [push,map_X,liftX]
    split <;> simp

theorem take_map [DecidableEq ι] (i : ι) {p : Polynomial ℂ} (b : p.Monic) (f : S ι ℂ) [Nontrivial R] :
    take i (p.map (algebraMap ℂ R)) (push ι R f) = push ι R (take i p f) := by
  have v : (push ι R).comp C = C.comp (algebraMap ℂ R) := RingHom.ext (map_C _)
  rw [take,take,lift_map,← Polynomial.coeff_map,Polynomial.map_modByMonic _ (b.map C),
    Polynomial.map_map,Polynomial.map_map,v,b.natDegree_map]

inductive Small (V : Submodule ℂ R) : S ι R → Prop
  | term (p : S ι ℂ) (z : R) (h : z ∈ V) : Small V (C z * push ι R p)
  | add {f g} (a : Small V f) (b : Small V g) : Small V (f+g)

namespace Small
variable {V W U : Submodule ℂ R} {f g : S ι R}
theorem mul (k : ∀ z ∈ V, ∀ t ∈ W, z*t ∈ U) (h : Small V f) (l : Small W g) :
    Small U (f*g) := by
  induction h with
  | add a b ia ib => rw [add_mul]; exact ia.add ib
  | term p z a =>
    induction l with
    | add _ _ ia ib => rw [mul_add]; exact ia.add ib
    | term q t b =>
      convert Small.term (p*q) (z*t) (k _ a _ b) using 1
      rw [map_mul,map_mul]; ring

theorem factor (h : Small V f) (p : S ι ℂ) : Small V (push ι R p * f) := by
  induction h with
  | add _ _ ia ib => rw [mul_add]; exact ia.add ib
  | term q t b =>
    convert Small.term (p*q) t b using 1
    rw [map_mul]; ring

theorem constant {z : R} (h : z ∈ V) : Small V (C z : S ι R) := by
  simpa using Small.term (1 : S ι ℂ) z h

theorem zero : Small V (0 : S ι R) := by simpa using constant (ι:=ι) V.zero_mem

theorem sum {κ : Type} (t : Finset κ) (u : κ → S ι R) (k : ∀ i ∈ t, Small V (u i)) :
    Small V (∑ i ∈ t, u i) := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero
  | @insert i s n h =>
    rw [Finset.sum_insert n]
    exact (k i (by simp)).add (h fun _ j => k _ (Finset.mem_insert_of_mem j))

theorem at_point (h : Small V f) (c : ι → ℂ) :
    eval (fun j => algebraMap ℂ R (c j)) f ∈ V := by
  induction h with
  | add _ _ ia ib => rw [map_add]; exact V.add_mem ia ib
  | term p z a =>
    rw [map_mul,eval_C,eval_point,mul_comm,← Algebra.smul_def]
    exact V.smul_mem _ a

theorem closed [DecidableEq ι] [Nontrivial R] (h : Small V f) (i : ι) {p : Polynomial ℂ} (b : p.Monic) :
    Small V (take i (p.map (algebraMap ℂ R)) f) := by
  induction h with
  | add _ _ ia ib => rw [take_add]; exact ia.add ib
  | term q z a =>
    rw [take_mul _ (liftC i z),take_map i b]
    exact Small.term _ _ a
end Small

end SP03.QuadSpan
end
