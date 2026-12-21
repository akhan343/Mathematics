module
public import SP03.SparsePattern

/-! An exact quotient over a smaller rational function field. The surviving roots carry their local lengths. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge.Plane
open Matrix


namespace Pole
variable {m : ℕ} {f : Series.F ≃+* ℂ} {U Z V : Mat m Series.F} {p q : ℚ}

variable {D Y : ComplexMat m} {S : Set (Entry m)} {d : Idx m → ℂ}


open MvPolynomial PrimeFiber Module

abbrev Param (m : ℕ) := ↥(positions m)
abbrev Coeff (m : ℕ) := FractionRing (MvPolynomial (Param m) ℚ)
def sparse (m : ℕ) : Mat m (Coeff m) :=
  of fun i j => if h : (i,j) ∈ positions m then
    algebraMap (MvPolynomial (Param m) ℚ) (Coeff m) (X ⟨(i,j),h⟩) else 0

abbrev SparseRing (m : ℕ) := AlgebraAt (sparse m)
def sparseDegree (m : ℕ) := finrank (Coeff m) (SparseRing m)

theorem sparse_dimension (m : ℕ) : sparseDegree m=edDegree m := by
  obtain ⟨U,t,_⟩ := witnesses m
  let x : Param m → ℂ := fun i => flat U i.val
  have v : AlgebraicIndependent ℚ x := t.comp Subtype.val Subtype.val_injective
  have inj : Function.Injective (MvPolynomial.aeval (R:=ℚ) x).toRingHom := v
  let φ : Coeff m →+* ℂ := IsFractionRing.lift inj
  have b : Sample (positions m) (φ.mapMatrix (sparse m)) := by
    constructor
    · intro i j h
      change φ (sparse m i j)=0
      simp [sparse,show (i,j)∉positions m from h]
    have e : (fun i : Param m => flat (φ.mapMatrix (sparse m)) i.val)=x := by
      funext a
      rcases a with ⟨⟨i,j⟩,h⟩
      change φ (sparse m i j)=x ⟨(i,j),h⟩
      rw [sparse,of_apply,dite_eq_left h]
      exact (IsFractionRing.lift_algebraMap inj (X ⟨(i,j),h⟩)).trans (aeval_X _ _)
    exact e.symm ▸ v
  exact (base_dimension φ (sparse m)).trans (sparse_length b).2

theorem sparse_finite (m : ℕ) : Module.Finite (Coeff m) (SparseRing m) := by
  apply Module.finite_of_finrank_pos
  change 0<sparseDegree m
  rw [sparse_dimension]
  exact (degree_bounds m).1

theorem sparse_criterion (m n : ℕ) : GenericCount m n ↔ sparseDegree m=n := by
  rw [generic_iff_degree,sparse_dimension]

theorem rank_four_reduction : Fintype.card (Param 4)=16 ∧
    Module.Finite (Coeff 4) (SparseRing 4) ∧
    GenericCount 4 (finrank (Coeff 4) (SparseRing 4)) := by
  exact ⟨by rw [Fintype.card_coe,parameters_four],sparse_finite 4,
    generic_iff_degree.mpr (sparse_dimension 4).symm⟩

theorem sparse_disproof (h : sparseDegree 4<65664) :
    ¬∀ m, 1≤m → GenericCount m (prediction m) := by
  intro v
  have g := (sparse_criterion _ _).mp (v 4 (by decide))
  rw [g,SP03.different.1] at h
  exact lt_irrefl _ h

end Pole

end SP03.Series.Gauge.Plane
end

