module
public import SP03.JetFrameTraceThird

/-! A nonzero fourth radial coefficient and nonzero angular derivative
suffice to match any transverse velocity up to scale. -/
@[expose] public section
noncomputable section
namespace SP03.Series.JetFrame.TraceFlow
open Matrix
set_option maxHeartbeats 3100000
variable {P Y E' D : M ℂ} {q : B ℂ}

theorem transverse (s : Shape P) (hq : P 2 1*q=1) (hR : P 2 2=0)
    (hy : (Y 3 0)ᵀ ≠ Y 3 0) (hg : skewGap E' ≠ 0)
    (hw : (D 3 0)ᵀ = D 3 0) (hd : tau P q D ≠ 0) :
    ∃ (μ b : ℂ) (T : M ℂ) (a m c d f j v : B ℂ), b≠0 ∧ FreeBlocks T ∧ jᵀ=j ∧ vᵀ=v ∧
      T + (E'+μ • D) + actC v*anchor + actA a m c d * P + P*actB f j = b • Y := by
  have gy : skewGap Y ≠ 0 := mt (skewGap_zero Y).mp hy
  let b := skewGap E' / skewGap Y
  have b0 : b ≠ 0 := div_ne_zero hg gy
  have by' : skewGap (b • Y) = skewGap E' := by
    simp only [skewGap,Matrix.smul_apply,smul_eq_mul,← mul_sub]
    exact div_mul_cancel₀ _ gy
  let μ := (tau P q (b • Y) - tau P q E') / tau P q D
  have sym : ((b • Y-(E'+μ • D)) 3 0)ᵀ = (b • Y-(E'+μ • D)) 3 0 := by
    rw [← skewGap_zero]
    have m : skewGap (b • Y-(E'+μ • D)) =
        skewGap (b • Y) - (skewGap E'+μ * skewGap D) := by
      simp only [skewGap,Matrix.sub_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
      ring
    rw [m,by',(skewGap_zero D).mpr hw,mul_zero,add_zero,sub_self]
  have t : spinTrace P q (b • Y-(E'+μ • D)) = 0 := by
    rw [spinTrace_sub]
    change tau P q (b • Y) - tau P q (E'+μ • D) = 0
    rw [tau_add,tau_smul P q D μ,show μ * tau P q D = _ from div_mul_cancel₀ _ hd]
    abel
  obtain ⟨T,a,m,c,d,f,j,v,w,hj,hv,g⟩ := span s hq hR sym t
  refine ⟨μ,b,T,a,m,c,d,f,j,v,b0,w,hj,hv,?_⟩
  rw [sub_eq_iff_eq_add.mp g]
  abel

end SP03.Series.JetFrame.TraceFlow
end
