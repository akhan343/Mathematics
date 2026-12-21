module
public import SP03.ConeDrive

/-! A constant matrix and an Euler eigenvector of weight one give a
polynomial in the scalar argument whose n-th coefficient has weight n. -/
@[expose] public section
noncomputable section
namespace SP03.Series.PoleVariation
open Matrix Gauge.Plane.Pole DiagPhase PrimeFiber
set_option maxHeartbeats 800000

variable {δ : Derv} {U : HF} {V : M}

private def Weight (δ : Derv) (Q : Polynomial F) :=
  ∀ n : ℕ, differentiate 0 δ (Q.coeff n) = (n:F) * Q.coeff n

private theorem weight_add {A B : Polynomial F} (a : Weight δ A) (b : Weight δ B) :
    Weight δ (A+B) := by
  intro n
  rw [Polynomial.coeff_add,map_add,a n,b n,mul_add]

private theorem weight_mul {A B : Polynomial F} (a : Weight δ A) (b : Weight δ B) :
    Weight δ (A*B) := by
  intro n
  rw [Polynomial.coeff_mul,map_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  rintro ⟨i,j⟩ h
  have e : i+j=n := Finset.HasAntidiagonal.mem_antidiagonal.mp h
  dsimp
  rw [Derivation.leibniz,a i,b j,smul_eq_mul,smul_eq_mul,← e,Nat.cast_add]
  ring

private theorem weight_C {x : F} (h : differentiate 0 δ x = 0) : Weight δ (Polynomial.C x) := by
  intro n
  rw [Polynomial.coeff_C]
  split
  · subst n; simp [h]
  simp

private theorem weight_X {x : F} (h : differentiate 0 δ x = x) :
    Weight δ (Polynomial.X * Polynomial.C x) := by
  intro n
  rw [Polynomial.coeff_mul_C,Polynomial.coeff_X]
  split
  · subst n; simp [h]
  simp

private theorem weight_pow {A : Polynomial F} (a : Weight δ A) (k : ℕ) :
    Weight δ (A^k) := by
  induction k with
  | zero => simpa using (weight_C (δ:=δ) (x:=1) (by simp))
  | succ k ih => rw [pow_succ]; exact weight_mul ih a

private theorem weight_along (h : md (differentiate 0 δ) U=0) (w : md δ V=V)
    (P : MvPolynomial (Entry 4) F) (k : ∀ i, differentiate 0 δ (P.coeff i)=0) :
    Weight δ (PrimeFiber.along U (datum V) P) := by
  have l (i : Entry 4) : Weight δ (PrimeFiber.along U (datum V) (MvPolynomial.X i)) := by
    rw [PrimeFiber.along,MvPolynomial.eval₂Hom_X']
    change Weight δ (Polynomial.C (U i.1 i.2) + Polynomial.X * Polynomial.C
      (HahnSeries.single (0:ℚ) (V i.1 i.2)))
    apply weight_add (weight_C (congrArg (fun A : HF => A i.1 i.2) h))
    apply weight_X
    rw [diff_single,show δ (V i.1 i.2) = V i.1 i.2 from congrArg (fun A : M => A i.1 i.2) w]
  rw [P.as_sum,map_sum]
  apply Finset.sum_induction _ (Weight δ) (fun _ _ => weight_add)
  · simpa using (weight_C (δ:=δ) (x:=0) (by simp))
  intro i _
  rw [MvPolynomial.monomial_eq,map_mul,Finsupp.prod,map_prod]
  apply weight_mul
  · rw [PrimeFiber.along,MvPolynomial.eval₂Hom_C]
    exact weight_C (k i)
  apply Finset.prod_induction _ (Weight δ) (fun _ _ => weight_mul)
  · simpa using (weight_C (δ:=δ) (x:=1) (by simp))
  intro j _
  rw [map_pow]
  exact weight_pow (l j) _

theorem substitute {δ : Derv} {U : HF} {V : M} (h : md (differentiate 0 δ) U=0)
    (w : md δ V=V) (P : MvPolynomial (Entry 4) F) (k : ∀ i, differentiate 0 δ (P.coeff i)=0) :
    ∃ Q : Polynomial F, (∀ n : ℕ, differentiate 0 δ (Q.coeff n) = (n:F) * Q.coeff n) ∧
      Q.eval 0 = MvPolynomial.eval (PrimeFiber.entries U) P ∧
      ∀ r : ℚ, Q.eval (HahnSeries.single r 1) = MvPolynomial.eval (PrimeFiber.entries (drive U V r)) P := by
  refine ⟨PrimeFiber.along U (datum V) P,weight_along h w _ k,?_,?_⟩
  · rw [← Polynomial.coeff_zero_eq_eval_zero,PrimeFiber.along_zero]
  intro r
  clear k
  induction P using MvPolynomial.induction_on with
  | C a => rw [PrimeFiber.along,MvPolynomial.eval₂Hom_C,Polynomial.eval_C,MvPolynomial.eval_C]
  | add A B a b => rw [map_add,Polynomial.eval_add,a,b,map_add]
  | mul_X A i a =>
    rw [map_mul,Polynomial.eval_mul,a,map_mul,MvPolynomial.eval_X]
    congr 1
    rw [PrimeFiber.along,MvPolynomial.eval₂Hom_X']
    change Polynomial.eval _ (Polynomial.C (U i.1 i.2) + Polynomial.X * Polynomial.C
      (HahnSeries.single (0:ℚ) (V i.1 i.2))) = U i.1 i.2 + HahnSeries.single r (V i.1 i.2)
    rw [Polynomial.eval_add,Polynomial.eval_C,Polynomial.eval_mul,Polynomial.eval_X,
      Polynomial.eval_C,HahnSeries.single_mul_single,add_zero,one_mul]

#print axioms substitute

end SP03.Series.PoleVariation
end
