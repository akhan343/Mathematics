module
public import SP03.CentralDifferential

/-! An algebraic independence test and the field of constants for
variations normal to a central point. -/
@[expose] public section
noncomputable section
namespace SP03.Series
open Matrix Polynomial
variable {m : ℕ} {U Z : ComplexMat m}

def diffConstants (p : Derivation ℚ ℂ ℂ → Prop) : Subfield ℂ where
  carrier := {x | ∀ d, p d → d x=0}
  zero_mem' := fun _ _ => map_zero _
  one_mem' := fun d _ => d.map_one_eq_zero
  add_mem' h k d a := by rw [map_add,h d a,k d a,add_zero]
  mul_mem' h k d a := by rw [Derivation.leibniz,h d a,k d a,smul_zero,smul_zero,add_zero]
  neg_mem' h d a := by rw [map_neg,h d a,neg_zero]
  inv_mem' _ h d a := by rw [Derivation.leibniz_inv,h d a,smul_zero]

theorem diff_transcendental (d : Derivation ℚ ℂ ℂ) {x : ℂ} (n : d x ≠ 0)
    (R : Subalgebra ℚ ℂ) (z : ∀ y ∈ R, d y = 0) : Transcendental R x := by
  have h (p : Polynomial R) : d (aeval x p) = aeval x (derivative p)*d x := by
    induction p using Polynomial.induction_on with
    | C a => rw [aeval_C,derivative_C,map_zero,zero_mul]; exact z a a.property
    | add p q a b => rw [map_add,map_add,a,b,map_add,map_add,add_mul]
    | monomial k a e =>
      rw [pow_succ,← mul_assoc,derivative_mul,derivative_X,mul_one,map_mul,aeval_X,Derivation.leibniz,e,
        map_add,map_mul (aeval x) _ X,aeval_X]
      simp only [smul_eq_mul]
      ring
  intro alg
  obtain ⟨p,hp,g⟩ := alg
  have kill (n : ℕ) (p : Polynomial R) (l : p.natDegree ≤ n) (e : aeval x p=0) : p=0 := by
    induction n generalizing p with
    | zero =>
      rw [eq_C_of_natDegree_eq_zero (by omega : p.natDegree=0)] at e ⊢
      rw [aeval_C] at e
      rw [show p.coeff 0=0 from Subtype.ext e,map_zero]
    | succ k ih =>
      by_cases i : p.natDegree=0
      · rw [eq_C_of_natDegree_eq_zero i] at e ⊢
        rw [aeval_C] at e
        rw [show p.coeff 0=0 from Subtype.ext e,map_zero]
      have v := h p
      rw [e,map_zero,eq_comm,mul_eq_zero] at v
      have j := ih (derivative p) (Nat.le_of_lt_succ ((natDegree_derivative_lt i).trans_le l))
        (v.resolve_right n)
      exact (i (derivative_eq_zero.mp j)).elim
  exact hp (kill _ _ le_rfl g)

theorem free_independent {σ : Type} {u : σ → ℂ} (f : freeData u) :
    AlgebraicIndependent ℚ u := by
  classical
  apply algebraicIndependent_of_finite_type' (algebraMap ℚ ℂ).injective
  intro s _ _ i hi
  obtain ⟨d,h⟩ := f fun j => if j=i then 1 else 0
  apply diff_transcendental d (by simp [h])
  intro x hx
  induction hx using Algebra.adjoin_induction with
  | mem _ w =>
    obtain ⟨j,hj,rfl⟩ := w
    rw [h,ite_eq_right (show j ≠ i by rintro rfl; contradiction)]
  | algebraMap r => exact d.map_algebraMap r
  | add _ _ _ _ e g => rw [map_add,e,g,add_zero]
  | mul _ _ _ _ e g => rw [Derivation.leibniz,e,g,smul_zero,smul_zero,add_zero]

def fixed (U Z : ComplexMat m) : Subfield ℂ :=
  diffConstants fun d => Normal (flipJ Z) (md d U)

theorem fixed_central (a : AlgebraicIndependent ℚ (flat U)) (c : central U Z) :
    ∀ i j, flipJ Z i j ∈ fixed U Z := by
  intro i j d h
  change md d (flipJ Z) i j=0
  rw [md_flip,central_constant a c d h,flipJ,mul_zero,zero_mul]
  rfl

end SP03.Series
end
