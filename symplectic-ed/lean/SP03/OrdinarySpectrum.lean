module
public import SP03.Strata
public import Mathlib.LinearAlgebra.Eigenspace.Charpoly
public import TauCeti.RingTheory.Polynomial.Resultant.Discriminant
public import MathlibExt.LinearAlgebra.Eigenspace.DistinctEigenbasis

/-! A simple spectrum certificate for the ordinary transpose product. -/
@[expose] public section
noncomputable section
namespace SP03.Series
open Matrix Module
variable {m : ℕ} {U G : ComplexMat m}

def SimpleGram (U : ComplexMat m) :=
  IsUnit U.det ∧ (Uᵀ*U).charpoly.Separable

theorem simple_example (m : ℕ) : ∃ U : ComplexMat m, SimpleGram U := by
  let e := Fintype.equivFin (Idx m)
  let d : Idx m → ℕ := fun i => (e i).val + 1
  have p (i : Idx m) : 0 < d i := Nat.succ_pos _
  refine ⟨diagonal (fun i => (d i : ℂ)),?_,?_⟩
  · rw [det_diagonal,isUnit_iff_ne_zero,Finset.prod_ne_zero_iff]
    exact fun i _ => by exact_mod_cast (p i).ne'
  · rw [diagonal_transpose,diagonal_mul_diagonal,charpoly_diagonal,
      Polynomial.separable_prod_X_sub_C_iff]
    intro i j h
    change (d i:ℂ) * d i = (d j:ℂ) * d j at h
    have l : d i * d i = d j * d j := by exact_mod_cast h
    have k : d i = d j := by nlinarith
    exact e.injective (Fin.ext (Nat.add_right_cancel k))

open MvPolynomial

def discriminantTest (m : ℕ) : MvPolynomial (Entry m) ℚ :=
  let A : Mat m (MvPolynomial (Entry m) ℚ) := of fun i j => X (i,j)
  A.det * (Aᵀ*A).charpoly.discr

theorem discriminant_spec (U : ComplexMat m) :
    aeval (flat U) (discriminantTest m) ≠ 0 ↔ SimpleGram U := by
  let A : Mat m (MvPolynomial (Entry m) ℚ) := of fun i j => X (i,j)
  let f := (aeval (R:=ℚ) (flat U)).toRingHom
  have e : f.mapMatrix A = U := by
    ext i j
    exact aeval_X (flat U) (i,j)
  have k : (Aᵀ*A).charpoly.map f = (Uᵀ*U).charpoly := by
    rw [← Matrix.charpoly_map,← RingHom.mapMatrix_apply,map_mul,
      show f.mapMatrix Aᵀ = (f.mapMatrix A)ᵀ from rfl,e]
  have n : f (Aᵀ*A).charpoly.leadingCoeff ≠ 0 := by
    rw [(Aᵀ*A).charpoly_monic.leadingCoeff,map_one]
    exact one_ne_zero
  change f (A.det * (Aᵀ*A).charpoly.discr) ≠ 0 ↔ _
  rw [map_mul,mul_ne_zero_iff,RingHom.map_det,e,← Polynomial.separable_map_iff_map_discr_ne_zero _ f n,
    k,SimpleGram,isUnit_iff_ne_zero]

theorem discriminant_nonzero (m : ℕ) : discriminantTest m ≠ 0 := by
  obtain ⟨V,h⟩ := simple_example m
  exact fun e => (discriminant_spec V).mpr h (by rw [e,map_zero])

theorem simple_independent (a : AlgebraicIndependent ℚ (flat U)) : SimpleGram U :=
  (discriminant_spec U).mp fun h => discriminant_nonzero m (algebraicIndependent_iff.mp a _ h)

theorem simple_open (m : ℕ) : OnOpen fun u : Coords m => SimpleGram (matrixOf u) := by
  let p := MvPolynomial.map (algebraMap ℚ ℂ) (discriminantTest m)
  have h (u : Coords m) : eval u p ≠ 0 ↔ SimpleGram (matrixOf u) := by
    rw [← discriminant_spec,flat_matrix,aeval_def,← eval_map]
  obtain ⟨V,v⟩ := simple_example m
  exact ⟨p,fun w => (h (flat V)).mpr v (by rw [w,map_zero]),fun u => (h u).mp⟩

open Polynomial in
theorem many_eigenvalues (T : Module.End ℂ (Idx m → ℂ)) (h : T.charpoly.Separable) :
    Fintype.card T.Eigenvalues = finrank ℂ (Idx m → ℂ) := by
  classical
  have i : ∀ z : ℂ, T.HasEigenvalue z ↔ z ∈ T.charpoly.roots.toFinset := by
    intro z
    rw [T.hasEigenvalue_iff_isRoot_charpoly,Multiset.mem_toFinset,
      mem_roots T.charpoly_monic.ne_zero]
  let e : T.Eigenvalues ≃ ↥T.charpoly.roots.toFinset := Equiv.subtypeEquivRight i
  rw [Fintype.card_congr e,Fintype.card_coe,Multiset.toFinset_card_of_nodup (nodup_roots h),
    ← (IsAlgClosed.splits _).natDegree_eq_card_roots,T.charpoly_natDegree]

theorem spectral_basis (h : G.charpoly.Separable) :
    ∃ (R : ComplexMat m) (d : Idx m → ℂ),
      IsUnit R.det ∧ Function.Injective d ∧ G*R = R*diagonal d := by
  let T : Module.End ℂ (Idx m → ℂ) := G.mulVecLin
  have s : T.charpoly.Separable := by rwa [show T = G.mulVecLin from rfl,charpoly_mulVecLin]
  have c := many_eigenvalues T s
  obtain ⟨b,k⟩ := T.exists_eigenbasis_of_card_eigenvalues_eq_finrank c
  rw [finrank_fintype_fun_eq_card] at c
  let e : Idx m ≃ T.Eigenvalues := Fintype.equivOfCardEq c.symm
  let R : ComplexMat m := of fun i j => b (e j) i
  let d : Idx m → ℂ := fun i => (e i).val
  refine ⟨R,d,?_,fun i j eq => e.injective (Subtype.ext eq),?_⟩
  · rw [← Matrix.isUnit_iff_isUnit_det,← mulVec_injective_iff_isUnit,mulVec_injective_iff]
    exact b.linearIndependent.comp e e.injective
  · ext i j
    rw [Matrix.mul_diagonal,mul_comm]
    exact congrFun (k (e j)).apply_eq_smul i

end SP03.Series
end
