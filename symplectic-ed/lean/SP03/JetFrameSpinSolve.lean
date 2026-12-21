module
public import SP03.JetFrameSpinFirst

/-! A second-order motion in any transverse direction, up to nonzero
scale. The first trace must vanish, and the next two scalar tests
must be nonzero. -/
@[expose] public section
noncomputable section
namespace SP03.Series.JetFrame
open Matrix
set_option maxHeartbeats 3600000
variable {P Y : M ℂ} {q : B ℂ}

theorem spinTrace_sub (P : M ℂ) (q : B ℂ) (X Y : M ℂ) :
    spinTrace P q (X-Y) = spinTrace P q X - spinTrace P q Y := by
  simp only [spinTrace,Matrix.sub_apply,Matrix.mul_sub,trace_add,trace_sub]
  abel

theorem spin_solve (s : Shape P) (hq : P 2 1 * q = 1) (hR : P 2 2 = 0)
    (hy : (Y 3 0)ᵀ ≠ Y 3 0)
    (ht : ((canonical P).linear 3 2 + q * (canonical P).linear 2 0).trace = 0)
    (hs : spinSkew P q ≠ 0) (hd : spinSlope P q ≠ 0) :
    ∃ (r : ℂ) (T T' : M ℂ) (a b c d f u v a' b' c' d' f' j' v' : B ℂ),
      r ≠ 0 ∧ FreeBlocks T ∧ FreeBlocks T' ∧ uᵀ = -u ∧ vᵀ = v ∧ j'ᵀ = j' ∧ v'ᵀ = v' ∧
      T + (canonical P).linear + actC v * anchor + actA a b c d * P + P * spinB f u = 0 ∧
      T' + spinAccel P T (actA a b c d) (spinB f u) (actC v) +
          actC v' * anchor + actA a' b' c' d' * P + P * actB f' j' = r • Y := by
  have gy : skewGap Y ≠ 0 := mt (skewGap_zero Y).mp hy
  let r := spinSkew P q / skewGap Y
  have r0 : r ≠ 0 := div_ne_zero hs gy
  have ry : skewGap (r • Y) = spinSkew P q := by
    simp only [skewGap,Matrix.smul_apply,smul_eq_mul,← mul_sub]
    exact div_mul_cancel₀ _ gy
  obtain ⟨T,f,v,hv,w⟩ := spinFirst s hq hR ht
  let θ := (spinTrace P q (r • Y) - spinVar P q T - spinConst P q f v) / spinSlope P q
  have u : (θ • k : B ℂ)ᵀ = -(θ • k) := by rw [transpose_smul,k_tr,smul_neg]
  obtain ⟨a,b,c,d,t,z⟩ := w θ
  let E := spinAccel P (T + θ • spinDir P q) (actA a b c d) (spinB f (θ • k)) (actC v)
  have sym : ((r • Y-E) 3 0)ᵀ = (r • Y-E) 3 0 := by
    rw [← skewGap_zero]
    have m : skewGap (r • Y-E) = skewGap (r • Y) - skewGap E := by
      simp only [skewGap,Matrix.sub_apply]
      abel
    rw [m,ry,show skewGap E = spinSkew P q from spinAccel_gap s hq hR t u z,sub_self]
  have tau : spinTrace P q (r • Y-E) = 0 := by
    rw [spinTrace_sub,show spinTrace P q E = _ from spinAccel_trace s hq hR t z,
      spinVar_angle,show θ * spinSlope P q = _ from div_mul_cancel₀ _ hd]
    abel
  obtain ⟨T',a',b',c',d',f',j',v',t',hj,hv',g⟩ := span s hq hR sym tau
  refine ⟨r,_,T',a,b,c,d,f,θ • k,v,a',b',c',d',f',j',v',r0,t,t',u,hv,hj,hv',z,?_⟩
  rw [sub_eq_iff_eq_add.mp g]
  unfold E
  abel

#print axioms spin_solve

end SP03.Series.JetFrame
end
