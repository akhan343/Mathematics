module
public import SP03.SymmetricCutProjection
public import SP03.PrimeTest
public import Mathlib.RingTheory.Nakayama

/-! A projected affine quotient can be bounded after reduction of an integral lift.
The special algebra need not be reduced. Only the projected classes need generators.
-/
@[expose] public section
noncomputable section
namespace SP03.SymmetricCut.Place
open Matrix MvPolynomial PrimeFiber PrimeLift Module
set_option maxHeartbeats 1500000

variable {m n : ℕ} {R k : Type} [CommRing R] [Field k]

abbrev cls (U : Mat m k) := Ideal.Quotient.mkₐ k (ideal U)

section
variable {D : Type} [CommRing D] [Algebra R D]
  {U : Mat m R} {f : R →+* k} {w : Entry m → D}
abbrev ev (w : Entry m → D) := MvPolynomial.aeval (R:=R) w
def lattice (w : Entry m → D) := (ev (R:=R) w).range.toSubmodule

theorem fg (h : ∀ i, IsIntegral R (w i)) : (lattice (R:=R) w).FG := by
  rw [lattice,ev,MvPolynomial.aeval_range]
  exact fg_adjoin_of_finite (Set.finite_range _) (by rintro _ ⟨i,rfl⟩; exact h i)

theorem ev_mem (q : Pol m R) : ev w q ∈ lattice (R:=R) w := ⟨q,rfl⟩

theorem small_eval {q : Pol m R} (h : MvPolynomial.map f q = 0) :
    ev w q ∈ RingHom.ker f • lattice (R:=R) w := by
  rw [q.as_sum,map_sum]
  refine Submodule.sum_mem _ fun s _ => ?_
  have a : q.coeff s ∈ RingHom.ker f := by
    rw [RingHom.mem_ker,← MvPolynomial.coeff_map,h,AddMonoidAlgebra.coeff_zero]; rfl
  rw [monomial_eq,map_mul,ev,aeval_C,← Algebra.smul_def]
  exact Submodule.smul_mem_smul a (ev_mem _)

theorem zero_mod (s : Function.Surjective f) (z : ideal U ≤ RingHom.ker (ev w))
    {q : Pol m R} (h : cls (f.mapMatrix U) (MvPolynomial.map f q) = 0) :
    ev w q ∈ RingHom.ker f • lattice (R:=R) w := by
  have a : MvPolynomial.map f q ∈ ideal (f.mapMatrix U) := Ideal.Quotient.eq_zero_iff_mem.mp h
  rw [← map_ideal,Ideal.mem_map_iff_of_surjective _ (MvPolynomial.map_surjective f s)] at a
  obtain ⟨b,t,r⟩ := a
  have l := small_eval (w:=w) (q:=q-b) (f:=f) (by rw [map_sub,r,sub_self])
  rwa [map_sub,show ev w b=0 from z t,sub_zero] at l

theorem lift_span (s : Function.Surjective f) (z : ideal U ≤ RingHom.ker (ev w))
    {S : Submodule R D} {b : Fin n → Pol m R} (v : ∀ i, ev w (b i) ∈ S)
    {q : Pol m R} (h : cls (f.mapMatrix U) (MvPolynomial.map f q) ∈
      Submodule.span k (Set.range fun i => cls (f.mapMatrix U) (MvPolynomial.map f (b i)))) :
    ev w q ∈ S ⊔ RingHom.ker f • lattice (R:=R) w := by
  rw [Submodule.mem_span_range_iff_exists_fun] at h
  obtain ⟨c,g⟩ := h
  choose d t using fun i => s (c i)
  let r := ∑ i, C (d i) * b i
  have e : cls (f.mapMatrix U) (MvPolynomial.map f (q-r)) = 0 := by
    simp only [r,map_sub,map_sum, map_mul, MvPolynomial.map_C,t]
    simp only [← map_mul (cls _),← MvPolynomial.smul_eq_C_mul,map_smul,g,sub_self]
  have a := zero_mod (w:=w) s z e
  rw [map_sub] at a
  refine Submodule.mem_sup.mpr ⟨_,?_,_,a,add_sub_cancel _ _⟩
  simp only [r,map_sum,← MvPolynomial.smul_eq_C_mul,map_smul]
  exact S.sum_mem fun i _ => S.smul_mem _ (v i)
end

section
variable {D : Type} [CommRing D] [Algebra R ℂ] [Algebra ℂ D] [Algebra R D]
  [IsScalarTower R ℂ D] {U : Mat m R} {f : R →+* k} {w : Entry m → D}

/-- Nakayama applied before projection. Integral coordinates make the evaluation
lattice finite. An unnormalized projector of weight eight preserves it. -/
theorem rank_lift (s : Function.Surjective f) (r : RingHom.ker f ≤ Ring.jacobson R)
    (u : IsUnit (8 : R)) (z : ideal U ≤ RingHom.ker (ev w))
    (h : ∀ i, IsIntegral R (w i))
    (dense : ∀ S : Submodule ℂ D, (∀ q : Pol m R, ev w q ∈ S) → S = ⊤)
    (P : D →ₗ[ℂ] D) (W : Submodule ℂ D) (incl : ∀ d, P d ∈ W)
    (eigen : ∀ d ∈ W, P d = (8 : ℂ) • d)
    (T : Pol m R → Pol m R) (comp : ∀ q, ev w (T q) = P (ev w q))
    (b : Fin n → Pol m R)
    (span : ∀ q, cls (f.mapMatrix U) (MvPolynomial.map f (T q)) ∈
      Submodule.span k (Set.range fun i => cls (f.mapMatrix U) (MvPolynomial.map f (b i)))) :
    finrank ℂ W ≤ n := by
  let V := Submodule.span ℂ (Set.range fun i => P (ev w (b i)))
  let S := (V.comap P).restrictScalars R
  have a : lattice (R:=R) w ≤ S := by
    apply Submodule.le_of_le_smul_of_le_jacobson (fg h) r
    rintro _ ⟨q,rfl⟩
    let H := S ⊔ RingHom.ker f • lattice (R:=R) w
    have t : ev w (T q) ∈ H := lift_span s z (S:=S) (b:=b)
      (fun i => Submodule.subset_span ⟨i,rfl⟩) (span q)
    rw [comp] at t
    have g : (8 : R) • ev w q - P (ev w q) ∈ S := by
      change P _ ∈ V
      rw [map_sub,← IsScalarTower.algebraMap_smul ℂ (8:R),map_ofNat,map_smul,eigen _ (incl _),
        sub_self]
      exact V.zero_mem
    have v : (8 : R) • ev w q ∈ H := by
      simpa only [sub_add_cancel] using H.add_mem
        (show (8 : R) • ev w q - P (ev w q) ∈ H from (show S ≤ H from le_sup_left) g) t
    obtain ⟨a,l⟩ := isUnit_iff_exists_inv.mp u
    have y := H.smul_mem a v
    rwa [smul_smul,mul_comm,l,one_smul] at y
  have t := dense (V.comap P) (fun q => a (ev_mem q))
  have l : W ≤ V := by
    intro y v
    have p : P y ∈ V := show y ∈ V.comap P by rw [t]; trivial
    rw [eigen _ v] at p
    simpa only [inv_smul_smul₀ (by norm_num : (8:ℂ) ≠ 0)] using V.smul_mem (8:ℂ)⁻¹ p
  let : Module.Finite ℂ V := Module.Finite.iff_fg.mpr (Submodule.fg_span (Set.finite_range _))
  exact (Submodule.finrank_mono l).trans ((finrank_range_le_card _).trans_eq (Fintype.card_fin n))

end

end SP03.SymmetricCut.Place
end
