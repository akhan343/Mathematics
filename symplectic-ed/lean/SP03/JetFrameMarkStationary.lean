module
public import SP03.JetFrameMarkFirst

/-! At a mark the first two scalar obstructions vanish. The nonzero
angular slope then determines a unique first-order angular correction. -/
@[expose] public section
noncomputable section
namespace SP03.Series.JetFrame
open Matrix
set_option maxHeartbeats 3600000
variable {P : M ℂ} {q : B ℂ}

theorem markStationary (s : Shape P) (hq : P 2 1 * q = 1) (hR : P 2 2 = 0)
    (ht : ((canonical P).linear 3 2 + q * (canonical P).linear 2 0).trace = 0)
    (hs : spinSkew P q = 0) (hd : spinSlope P q ≠ 0) :
    ∃ (T : M ℂ) (a b c d f u v : B ℂ),
      FreeBlocks T ∧ uᵀ = -u ∧ vᵀ = v ∧
      T + (canonical P).linear + actC v * anchor + actA a b c d * P + P * spinB f u = 0 ∧
      let A := actA a b c d
      let B := spinB f u
      let E := spinAccel P T A B (actC v)
      (E 3 0)ᵀ = E 3 0 ∧ spinTrace P q E = 0 ∧
        skewGap (markThird P T A B E) = markGap P q := by
  let θ := markAngle P q
  have x := markBase_free s hq hR
  have y := spinDir_free s hq hR
  have t : FreeBlocks (markBase P q + θ • spinDir P q) :=
    ⟨fun i => by simp [x.col,y.col], fun i => by simp [x.row,y.row]⟩
  have u : (θ • k : B ℂ)ᵀ = -(θ • k) := by rw [transpose_smul,k_tr,smul_neg]
  obtain ⟨a,b,c,d,e⟩ := markLeft_repr P q
  obtain ⟨a',b',c',d',w⟩ := spinA_shift P q a b c d θ
  rw [e] at w
  have z := markFirst_eq P q θ
  rw [← w] at z
  refine ⟨_,a',b',c',d',_,_,_,t,u,markV_sym ht,z,?_,?_,?_⟩
  · rw [← skewGap_zero,spinAccel_gap s hq hR t u z,hs]
  · have j : θ * spinSlope P q =
        -(spinVar P q (markBase P q) + spinConst P q (markF P q) (markV P q)) := by
      rw [show θ = _ from markAngle_eq s hq hR,div_mul_cancel₀ _ hd]
    rw [spinAccel_trace s hq hR t z,spinVar_angle,j]
    abel
  rw [w]
  rfl

#print axioms markStationary
end SP03.Series.JetFrame
end
