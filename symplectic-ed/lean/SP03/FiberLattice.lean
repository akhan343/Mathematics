module
public import SP03.ThreeSpecialization
public import SP03.PrimeQuotient
public import Mathlib.RingTheory.Nakayama

/-! The evaluation lattice of a finite family of integral matrices. Reduction of coefficients and Nakayama's lemma. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge.Plane
open Matrix


namespace Pole
open MvPolynomial PrimeFiber
variable {m n k : ℕ}


theorem residue_surjective : Function.Surjective reduction := by
  intro c
  refine ⟨constants c,?_⟩
  change (HahnSeries.single (0:ℚ) c).coeff 0=c
  simp

theorem residue_radical : RingHom.ker reduction ≤ Ring.jacobson (↥integral) := by
  intro x hx
  rw [RingHom.mem_ker] at hx
  apply Ring.mem_jacobson_iff.mpr
  intro y
  let z := x*y+1
  have h : reduction z≠0 := by simp [z,hx]
  have b : z.val≠0 := by
    intro e
    exact h ((congrArg reduction (show z=0 from Subtype.ext e)).trans (map_zero _))
  exact isUnit_iff_exists_inv.mpr ⟨⟨_,test z h⟩, Subtype.ext (mul_inv_cancel₀ b)⟩

abbrev Ev (x : Entry m → Fin n → integral) :=
  MvPolynomial.aeval (R:=↥integral) x
def lattice (x : Entry m → Fin n → integral) := (Ev x).range.toSubmodule

theorem lattice_fg (x : Entry m → Fin n → integral) : (lattice x).FG := by
  rw [lattice,Ev,MvPolynomial.aeval_range]
  exact fg_adjoin_of_finite (Set.finite_range _) (fun z _ => IsIntegral.of_finite _ z)

theorem lattice_mem (x : Entry m → Fin n → integral) (p : PrimeFiber.Pol m integral) :
    Ev x p ∈ lattice x := ⟨p,rfl⟩

theorem evaluation_small (x : Entry m → Fin n → integral) {p : PrimeFiber.Pol m integral}
    (h : MvPolynomial.map reduction p=0) : Ev x p ∈ RingHom.ker reduction • lattice x := by
  rw [p.as_sum,map_sum]
  refine Submodule.sum_mem _ fun s _ => ?_
  have a : p.coeff s ∈ RingHom.ker reduction := by
    rw [RingHom.mem_ker,← MvPolynomial.coeff_map,h,AddMonoidAlgebra.coeff_zero]; rfl
  rw [monomial_eq,map_mul,Ev,aeval_C,← Algebra.smul_def]
  exact Submodule.smul_mem_smul a (lattice_mem _ _)

def classOf (U : Mat m integral) : PrimeFiber.Pol m integral →+* AlgebraAt (reduction.mapMatrix U) :=
  (Ideal.Quotient.mk _).comp (MvPolynomial.map reduction)

theorem class_surj (U : Mat m integral) : Function.Surjective (classOf U) :=
  Ideal.Quotient.mk_surjective.comp (MvPolynomial.map_surjective reduction residue_surjective)

theorem zero_class {x : Entry m → Fin n → integral} {U : Mat m integral}
    (h : ideal U ≤ RingHom.ker (Ev x)) {p : PrimeFiber.Pol m integral} (v : classOf U p=0) :
    Ev x p ∈ RingHom.ker reduction • lattice x := by
  have q : MvPolynomial.map reduction p ∈ ideal (reduction.mapMatrix U) :=
    Ideal.Quotient.eq_zero_iff_mem.mp v
  rw [← map_ideal,Ideal.mem_map_iff_of_surjective _
    (MvPolynomial.map_surjective reduction residue_surjective)] at q
  obtain ⟨b,t,r⟩ := q
  have w := evaluation_small x (p:=p-b) (by rw [map_sub,r,sub_self])
  rw [map_sub,show Ev x b=0 from h t,sub_zero] at w
  exact w


theorem lattice_generators {x : Entry m → Fin n → integral} {U : Mat m integral}
    (h : ideal U ≤ RingHom.ker (Ev x)) (p : Fin k → PrimeFiber.Pol m integral)
    (b : Submodule.span ℂ (Set.range (classOf U ∘ p))=⊤) :
    lattice x ≤ Submodule.span (↥integral) (Set.range (Ev x ∘ p)) := by
  let S := Submodule.span (↥integral) (Set.range (Ev x ∘ p))
  have lift (v : AlgebraAt (reduction.mapMatrix U)) :
      ∃ q, Ev x q ∈ S ∧ classOf U q=v := by
    have l : v ∈ Submodule.span ℂ (Set.range (classOf U ∘ p)) := by rw [b]; trivial
    induction l using Submodule.span_induction with
    | mem y t =>
      obtain ⟨i,rfl⟩ := t
      exact ⟨p i,Submodule.subset_span ⟨i,rfl⟩,rfl⟩
    | zero => exact ⟨0,by rw [map_zero]; exact S.zero_mem,map_zero _⟩
    | add _ _ _ _ e f =>
      obtain ⟨q,a,rfl⟩ := e
      obtain ⟨r,c,rfl⟩ := f
      exact ⟨q+r,by rw [map_add]; exact S.add_mem a c,map_add _ _ _⟩
    | smul a y _ t =>
      obtain ⟨z,rfl⟩ := residue_surjective a
      obtain ⟨q,v,rfl⟩ := t
      refine ⟨C z*q,?_,?_⟩
      · rw [map_mul,Ev,aeval_C,← Algebra.smul_def]
        exact S.smul_mem _ v
      rw [classOf,RingHom.comp_apply,map_mul,MvPolynomial.map_C]
      let f := Ideal.Quotient.mkₐ ℂ (ideal (reduction.mapMatrix U))
      change f (C (reduction z)*MvPolynomial.map reduction q)=reduction z • f _
      rw [← MvPolynomial.smul_eq_C_mul,map_smul]
  apply Submodule.le_of_le_smul_of_le_jacobson (lattice_fg x) residue_radical
  rintro _ ⟨q,rfl⟩
  obtain ⟨r,a,t⟩ := lift (classOf U q)
  have w := zero_class h (p:=q-r) (by rw [map_sub,t,sub_self])
  rw [map_sub] at w
  exact Submodule.mem_sup.mpr ⟨_,a,_,w,add_sub_cancel _ _⟩

end Pole

end SP03.Series.Gauge.Plane
end

