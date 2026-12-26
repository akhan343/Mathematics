module
public import SP03.SymmetricCutBorder
public import Mathlib.Algebra.Polynomial.RingDivision

/-! Comparing two matrices of divided differences modulo separated monic relations. -/
@[expose] public section
noncomputable section
namespace SP03.QuadSpan
open Matrix MvPolynomial
set_option maxHeartbeats 1200000
variable {ι R : Type} [CommRing R]
abbrev S (ι R : Type) [CommRing R] := MvPolynomial ι R

variable [DecidableEq ι]
def liftVar (i : ι) : S ι R →+* Polynomial (S ι R) :=
  eval₂Hom (Polynomial.C.comp C) fun j => if j=i then Polynomial.X else Polynomial.C (X j)
theorem liftC (i : ι) (z : R) : liftVar i (C z) = Polynomial.C (C z) := eval₂Hom_C _ _ _
theorem liftX (i j : ι) : liftVar i (X j : S ι R) =
    if j=i then Polynomial.X else Polynomial.C (X j) := eval₂Hom_X' _ _ _
theorem lift_eval (i : ι) (f : S ι R) :
    Polynomial.eval (X i) (liftVar i f) = f := by
  induction f using MvPolynomial.induction_on with
  | C c => rw [liftC,Polynomial.eval_C]
  | add _ _ u v => rw [map_add,Polynomial.eval_add,u,v]
  | mul_X _ j u => rw [map_mul,Polynomial.eval_mul,u,liftX]; split <;> simp_all

variable [Fintype ι] {y : ι → R} {P : ι → S ι R}
def delta (y : ι → R) (i : ι) : S ι R := X i - C (y i)
abbrev J (P : ι → S ι R) := Ideal.span (Set.range P)

theorem row_zero (i : ι) (M : Matrix ι ι (S ι R))
    (sep : ∀ i j, j ≠ i → liftVar i (P j) = Polynomial.C (P j))
    (z : (M *ᵥ delta y) i = 0) (w : ∀ j, j ≠ i → (M *ᵥ delta y) j = P j) :
    M.det ∈ J P := by
  let q := Ideal.Quotient.mk (J P)
  let t := (Polynomial.mapRingHom q).comp (liftVar i)
  have v (j) : t ((M *ᵥ delta y) j) = 0 := by
    by_cases k : j=i
    · rw [k,z,map_zero]
    rw [w _ k]
    change Polynomial.map q (liftVar i (P j)) = 0
    have g : q (P j)=0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨j,rfl⟩)
    rw [sep _ _ k,Polynomial.map_C,g,map_zero]
  have r : t (M.det * delta y i) = 0 := by
    have e := congrFun (mulVec_mulVec (delta y) M.adjugate M) i
    rw [adjugate_mul,smul_mulVec,one_mulVec,Pi.smul_apply,smul_eq_mul] at e
    rw [← e,mulVec,dotProduct,map_sum]
    exact Finset.sum_eq_zero (fun j _ => by rw [map_mul,v,mul_zero])
  have s : t (delta y i) = Polynomial.X - Polynomial.C (q (C (y i))) := by
    change Polynomial.map q (liftVar i (X i - C (y i))) = _
    simp only [map_sub,liftX,ite_true,liftC,Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C]
  rw [map_mul,s] at r
  have g : t M.det = 0 := (Polynomial.monic_X_sub_C _).mem_nonZeroDivisors.2 _ r
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change q M.det=0
  have k := congrArg (Polynomial.eval (q (X i))) g
  change Polynomial.eval _ (Polynomial.map q (liftVar i M.det)) = _ at k
  rwa [Polynomial.eval_map,Polynomial.eval₂_at_apply,lift_eval,Polynomial.eval_zero] at k

theorem compare (M N : Matrix ι ι (S ι R))
    (sep : ∀ i j, j ≠ i → liftVar i (P j) = Polynomial.C (P j))
    (a : M *ᵥ delta y = P) (b : N *ᵥ delta y = P) :
    M.det - N.det ∈ J P := by
  suffices ∀ s : Finset ι, ∀ W : Matrix ι ι (S ι R), W *ᵥ delta y = P →
      (∀ i ∉ s, W i = N i) → W.det - N.det ∈ J P from
    this .univ M a (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro W _ h
    have e : W=N := Matrix.ext fun i j => congrFun (h i (by simp)) j
    simp [e]
  | @insert i s _ ih =>
    intro W v h
    let U := W.updateRow i (N i)
    have g : U *ᵥ delta y = P := by
      funext j
      change U j ⬝ᵥ _ = _
      by_cases t : j=i
      · rw [t,show U i=N i from updateRow_self]; exact congrFun b i
      rw [show U j=W j from updateRow_ne t]
      exact congrFun v j
    have l : U.det-N.det ∈ J P := ih U g (fun j hj => by
      by_cases t : j=i
      · subst j; exact updateRow_self
      exact (updateRow_ne t).trans (h _ (by simp [t,hj])))
    let D := W.updateRow i (W i - N i)
    have f : D.det ∈ J P := by
      apply row_zero (y:=y) i D sep
      · change D i ⬝ᵥ _ = _
        rw [show D i=W i-N i from updateRow_self,sub_dotProduct]
        exact sub_eq_zero.mpr ((congrFun v i).trans (congrFun b i).symm)
      intro j t
      change D j ⬝ᵥ _ = _
      rw [show D j=W j from updateRow_ne t]
      exact congrFun v j
    have k := W.det_updateRow_add i (W i-N i) (N i)
    rw [sub_add_cancel,updateRow_eq_self] at k
    rw [k,add_sub_assoc]
    exact (J P).add_mem f l

end SP03.QuadSpan
end
