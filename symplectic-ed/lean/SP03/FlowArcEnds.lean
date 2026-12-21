module
public import SP03.CaseFlowThirteen

/-! Finite polynomial motions evaluated at a formal variable and at one. -/
@[expose] public section
noncomputable section
namespace SP03.Series.DiagPhase.PolynomialArc
open Matrix Gauge.Plane.Pole AlgBridge DiagonalLoss Triple.Census Triple.FourSplit
set_option maxHeartbeats 2500000

attribute [local instance 2000] HahnSeries.instAlgebra
open Polynomial
variable {n k : ℕ} {A B : M} {P Q : HF}

def Ends (n : ℕ) (P : HF) (A : M) :=
  ∀ i j, ∃ p : Polynomial ℂ, p.natDegree ≤ n ∧ aeval parameter p = P i j ∧ p.eval 1 = A i j

theorem Ends.widen (a : Ends n P A) (h : n ≤ k) : Ends k P A := by
  intro i j
  obtain ⟨p,v,t,u⟩ := a i j
  exact ⟨p,v.trans h,t,u⟩

theorem Ends.constant (A : M) : Ends 0 (datum A) A := by
  intro i j
  refine ⟨C (A i j),by simp,?_,eval_C⟩
  rw [aeval_C]; rfl

theorem Ends.id : Ends 0 1 1 := by simpa only [put_id] using Ends.constant (1:M)

theorem Ends.std : Ends 0 (SP03.std 4 F) J := by rw [std_const]; exact Ends.constant _

theorem Ends.add (a : Ends n P A) (b : Ends n Q B) : Ends n (P+Q) (A+B) := by
  intro i j
  obtain ⟨p,d,e,r⟩ := a i j
  obtain ⟨q,f,g,s⟩ := b i j
  exact ⟨p+q,(natDegree_add_le _ _).trans (max_le d f),
    by rw [map_add,e,g,Matrix.add_apply],by rw [eval_add,r,s,Matrix.add_apply]⟩

theorem Ends.sub (a : Ends n P A) (b : Ends n Q B) : Ends n (P-Q) (A-B) := by
  intro i j
  obtain ⟨p,d,e,r⟩ := a i j
  obtain ⟨q,f,g,s⟩ := b i j
  exact ⟨p-q,(natDegree_sub_le _ _).trans (max_le d f),
    by rw [map_sub,e,g,Matrix.sub_apply],by rw [eval_sub,r,s,Matrix.sub_apply]⟩

theorem Ends.mul (a : Ends n P A) (b : Ends k Q B) : Ends (n+k) (P*Q) (A*B) := by
  intro i j
  choose p d e r using fun x => a i x
  choose q f g s using fun x => b x j
  refine ⟨∑ x, p x * q x,natDegree_sum_le_of_forall_le _ _ (fun x _ =>
    (natDegree_mul_le).trans (Nat.add_le_add (d x) (f x))),?_,?_⟩
  · simp only [map_sum,map_mul,e,g,Matrix.mul_apply]
  · simp only [eval_finsetSum,eval_mul,r,s,Matrix.mul_apply]

theorem Ends.first (A : M) : Ends 2 (parameter • datum A) A := by
  intro i j
  refine ⟨X*C (A i j),natDegree_mul_le.trans (by simp),?_,by simp⟩
  rw [map_mul,aeval_X,aeval_C]
  rfl

theorem Ends.second (A : M) : Ends 2 (parameter^2 • datum A) A := by
  intro i j
  refine ⟨X^2*C (A i j),natDegree_mul_le.trans (by simp),?_,by simp⟩
  rw [map_mul,map_pow,aeval_X,aeval_C]
  rfl

theorem Ends.fixed (a : Ends n P A) : rot P = P := by
  ext i j : 1
  change turn (P i j) = _
  obtain ⟨p,d,e,u⟩ := a i j
  rw [← e]
  clear e d u
  induction p using Polynomial.induction_on' with
  | add p q h k => rw [map_add,map_add,h,k]
  | monomial n x =>
    rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow,aeval_X,aeval_C,map_mul,map_pow,turn_s]
    have c : turn (HahnSeries.C x) = HahnSeries.C x := by
      ext q
      rw [turn_coeff]
      by_cases h : q=0
      · subst q; rw [(phase_one_iff 0).mpr ⟨0,by simp⟩,one_mul]
      simp [HahnSeries.C,h]
    exact congrArg (· * parameter^n) c

theorem Ends.independent (a : Ends n P A) (h : AlgebraicIndependent ℚ (flat A))
    (g : F ≃+* ℂ) : AlgebraicIndependent ℚ (flat (g.mapMatrix P)) := by
  choose p _ t u using fun i : Entry 4 => a i.1 i.2
  let e : Polynomial ℂ →ₐ[ℚ] ℂ := (aeval (1:ℂ)).restrictScalars ℚ
  have l : e ∘ p = flat A := by
    funext i
    change aeval (1:ℂ) (p i) = _
    exact u i
  have b : AlgebraicIndependent ℚ p := AlgebraicIndependent.of_comp (f:=e) (l ▸ h)
  let y : F →ₐ[ℚ] ℂ := { g.toRingHom with commutes' := by intro r; simp }
  let z := y.comp ((aeval parameter : Polynomial ℂ →ₐ[ℂ] F).restrictScalars ℚ)
  have f : Function.Injective z := g.injective.comp (transcendental_iff_injective.mp parameter_trans)
  have m : z ∘ p = flat (g.mapMatrix P) := funext fun i => congrArg g (t i)
  rw [← m]
  exact b.map (f:=z) f.injOn

end SP03.Series.DiagPhase.PolynomialArc
end
