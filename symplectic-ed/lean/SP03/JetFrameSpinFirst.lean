module
public import SP03.JetFrameSpinInvariant

/-! A one-parameter family of first-order cancellations. Its parameter
is the velocity of the null two-plane in the angular direction. -/
@[expose] public section
noncomputable section
namespace SP03.Series.JetFrame
open Matrix
set_option maxHeartbeats 3100000
variable {P T : M ℂ} {q : B ℂ}

theorem spinB_shift (f : B ℂ) (θ : ℂ) :
    spinB f (θ • k) = actB f 0 + θ • spinB 0 k := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;> simp [actB,spinB]

theorem spinA_shift (P : M ℂ) (q a b c d : B ℂ) (θ : ℂ) :
    ∃ a' b' c' d', actA a' b' c' d' = actA a b c d + θ • spinLeft P q := by
  refine ⟨a + θ • (k*q*P 2 3)ᵀ,b + θ • ((2:ℂ)⁻¹ • (P 0 2*k)),
    c + θ • (-(k*q))ᵀ,d + θ • ((2:ℂ)⁻¹ • (P 1 2*k)),?_⟩
  ext i j : 1
  fin_cases i <;> fin_cases j <;>
    simp [actA,spinLeft,spinA,transpose_smul,transpose_add] <;> abel

theorem spinFirst (s : Shape P) (hq : P 2 1 * q = 1) (hR : P 2 2 = 0)
    (ht : ((canonical P).linear 3 2 + q * (canonical P).linear 2 0).trace = 0) :
    ∃ (T : M ℂ) (f v : B ℂ), vᵀ = v ∧ ∀ θ : ℂ, ∃ a b c d : B ℂ,
      FreeBlocks (T + θ • spinDir P q) ∧
      T + θ • spinDir P q + (canonical P).linear + actC v * anchor +
        actA a b c d * P + P * spinB f (θ • k) = 0 := by
  have x : (canonical P).linear 3 0 = 0 := rfl
  have h : ((-(canonical P).linear) 3 0)ᵀ = (-(canonical P).linear) 3 0 := by
    rw [Matrix.neg_apply,x,neg_zero,transpose_zero]
  have l : spinTrace P q (-(canonical P).linear) = 0 := by
    rw [spinTrace,Matrix.neg_apply,Matrix.neg_apply,Matrix.neg_apply,x,neg_zero,
      Matrix.mul_zero,sub_zero,Matrix.mul_neg,← neg_add,trace_neg,ht,neg_zero]
  obtain ⟨T,a,b,c,d,f,jj,v,t,_,hv,w⟩ := span s hq hR h l
  have y := congrArg (fun Y : M ℂ => Y 3 0) w
  simp only [Matrix.neg_apply,Matrix.add_apply,Matrix.mul_apply] at y
  simp [x,Fin.sum_univ_succ,t.row,s.row,s.col,actA,actB,actC,anchor] at y
  subst jj
  refine ⟨T,f,v,hv,?_⟩
  intro θ
  obtain ⟨a',b',c',d',e⟩ := spinA_shift P q a b c d θ
  have n := spinDir_free s hq hR
  refine ⟨a',b',c',d',⟨fun i => ?_,fun i => ?_⟩,?_⟩
  · simp [t.col,n.col]
  · simp [t.row,n.row]
  rw [e,spinB_shift,Matrix.mul_add,Matrix.add_mul,Matrix.smul_mul,Matrix.mul_smul,spinDir,
    smul_sub,smul_neg]
  linear_combination (norm := abel) -w

#print axioms spinFirst

end SP03.Series.JetFrame
end
