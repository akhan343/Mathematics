module
public import SP03.JetFrameMarkDelta
public import SP03.JetFrameMarkExtra

/-! The second cancellation admits a free angular motion. Its symmetric
stretch is fixed in advance, so the extra cubic term is fixed as well. -/
@[expose] public section
noncomputable section
namespace SP03.Series.JetFrame
open Matrix
set_option maxHeartbeats 3000000
variable {P E : M ℂ} {q : B ℂ}

theorem mark_move (s : Shape P) (hq : P 2 1 * q = 1) (hR : P 2 2 = 0)
    (h : (E 3 0)ᵀ = E 3 0) (l : spinTrace P q E = 0) :
    ∃ (v : B ℂ) (T : M ℂ), vᵀ = v ∧ ∀ θ : ℂ, ∃ a b c d f jj : B ℂ,
      FreeBlocks (T + θ • spinDir P q) ∧ jjᵀ = jj ∧
      T + θ • spinDir P q + E + actC v * anchor +
        actA a b c d * P + P * (actB f jj + spinB 0 (θ • k)) = 0 := by
  have x : ((-E) 3 0)ᵀ = (-E) 3 0 := by rw [Matrix.neg_apply,transpose_neg,h]
  have y : spinTrace P q (-E) = 0 := by
    rw [← zero_sub E,spinTrace_sub,l,sub_zero]
    simp [spinTrace]
  obtain ⟨T,a,b,c,d,f,jj,v,t,r,hv,w⟩ := span s hq hR x y
  refine ⟨v,T,hv,?_⟩
  intro θ
  obtain ⟨a',b',c',d',e⟩ := spinA_shift P q a b c d θ
  have n := spinDir_free s hq hR
  have p : spinB (0 : B ℂ) (θ • k) = θ • spinB 0 k := by
    ext i j : 1
    fin_cases i <;> fin_cases j <;> simp [spinB]
  refine ⟨a',b',c',d',f,jj,⟨fun i => ?_,fun i => ?_⟩,r,?_⟩
  · simp [t.col,n.col]
  · simp [t.row,n.row]
  rw [e,p,Matrix.mul_add,Matrix.add_mul,Matrix.smul_mul,Matrix.mul_smul,spinDir,
    smul_sub,smul_neg]
  linear_combination (norm := abel) -w

end SP03.Series.JetFrame
end
