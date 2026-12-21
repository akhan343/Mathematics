module
public import SP03.SteinSymbolic

/-! Rational expressions in graph coordinates inside an arbitrary commutative ring. -/
@[expose] public section
noncomputable section
namespace SP03.Stein
open Matrix
variable {m : ℕ}

open MvPolynomial
variable {B : Type} [CommRing B] {ι : Type}
def fractions (g : ℚ →+* B) (t : ι → B) : Subring B :=
  let e := eval₂Hom g t
  { carrier := {x | ∃ p q, IsUnit (e q) ∧ e q*x=e p}
    zero_mem' := ⟨0,1,by simp⟩
    one_mem' := ⟨1,1,by simp⟩
    neg_mem' := by
      rintro x ⟨p,q,u,h⟩
      exact ⟨-p,q,u,by rw [mul_neg,h,map_neg]⟩
    add_mem' := by
      rintro x y ⟨p,q,u,h⟩ ⟨r,s,v,k⟩
      refine ⟨p*s+q*r,q*s,by rw [map_mul]; exact u.mul v,?_⟩
      rw [map_mul,map_add,map_mul,map_mul,← h,← k]
      ring
    mul_mem' := by
      rintro x y ⟨p,q,u,h⟩ ⟨r,s,v,k⟩
      refine ⟨p*r,q*s,by rw [map_mul]; exact u.mul v,?_⟩
      rw [map_mul,map_mul,← h,← k]
      ring }

variable {g : ℚ →+* B} {t : ι → B} {x y : B}

theorem poly_mem (g : ℚ →+* B) (t : ι → B) (p : MvPolynomial ι ℚ) :
    eval₂Hom g t p ∈ fractions g t := by
  exact ⟨p,1,by simp⟩

theorem var_mem (g : ℚ →+* B) (t : ι → B) (i : ι) :
    t i ∈ fractions g t := by simpa using poly_mem g t (X i)

theorem fraction_inv (h : x ∈ fractions g t) (k : x*y=1) : y ∈ fractions g t := by
  obtain ⟨p,q,u,e⟩ := h
  have z : IsUnit x := IsUnit.of_mul_eq_one y k
  exact ⟨q,p,by rw [← e]; exact u.mul z,by rw [← e,mul_assoc,k,mul_one]⟩

theorem fractions_inj (f : B →+* ℂ) (a : AlgebraicIndependent ℚ (f ∘ t))
    (all : ∀ x, x ∈ fractions g t) : Function.Injective f := by
  have norm (p : MvPolynomial ι ℚ) : f (eval₂Hom g t p) = aeval (f ∘ t) p := by
    induction p using MvPolynomial.induction_on with
    | C c =>
      rw [eval₂Hom_C,aeval_C]
      exact DFunLike.congr_fun (Subsingleton.elim (f.comp g) (algebraMap ℚ ℂ)) c
    | add p q l r => rw [map_add,map_add,l,r,map_add]
    | mul_X p i k => rw [map_mul,map_mul,k,eval₂Hom_X',map_mul,aeval_X]; rfl
  rw [injective_iff_map_eq_zero]
  intro x z
  obtain ⟨p,q,u,k⟩ := all x
  have e := congrArg f k
  rw [map_mul,z,mul_zero,norm] at e
  have t0 : p=0 := a (e.symm.trans (map_zero _).symm)
  rw [t0,map_zero] at k
  exact u.mul_left_cancel (k.trans (mul_zero _).symm)

theorem fraction_base {K : Type} [Field K] (j : K →+* B)
    (g : ℚ →+* B) (t : ι → B) {σ : Type} [Algebra (MvPolynomial σ ℚ) K]
    [IsFractionRing (MvPolynomial σ ℚ) K]
    (v : ∀ i, j (algebraMap (MvPolynomial σ ℚ) K (X i)) ∈ fractions g t) (z : K) :
    j z ∈ fractions g t := by
  let e := algebraMap (MvPolynomial σ ℚ) K
  let S := fractions g t
  have p (w : MvPolynomial σ ℚ) : j (e w) ∈ S := by
    induction w using MvPolynomial.induction_on with
    | C c =>
      have h : j (e (C c))=g c :=
        DFunLike.congr_fun (Subsingleton.elim (j.comp (e.comp C)) g) c
      rw [h]
      simpa using poly_mem g t (C c)
    | add r s hr hs => rw [map_add,map_add]; exact S.add_mem hr hs
    | mul_X r i hr => rw [map_mul,map_mul]; exact S.mul_mem hr (v i)
  obtain ⟨r,s,h,rfl⟩ := IsFractionRing.div_surjective (MvPolynomial σ ℚ) z
  have ne : e s ≠ 0 := (IsFractionRing.injective (MvPolynomial σ ℚ) K).ne
    (nonZeroDivisors.ne_zero h) |>.trans_eq (map_zero e)
  rw [div_eq_mul_inv,map_mul]
  exact S.mul_mem (p r) (fraction_inv (p s) (by rw [← map_mul,mul_inv_cancel₀ ne,map_one]))

end SP03.Stein
