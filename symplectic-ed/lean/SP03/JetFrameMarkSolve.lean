module
public import SP03.JetFrameMarkMove

/-! Two cancellations and a third-order transverse motion at a mark.
The part of the third coefficient symmetric in the lower left corner
may be specified after the first two stretches are fixed. -/
@[expose] public section
noncomputable section
namespace SP03.Series.JetFrame
open Matrix
set_option maxHeartbeats 4500000
variable {P Y : M ℂ} {q : B ℂ}

theorem mark_solve (s : Shape P) (hq : P 2 1 * q = 1) (hR : P 2 2 = 0)
    (hy : (Y 3 0)ᵀ ≠ Y 3 0)
    (ht : ((canonical P).linear 3 2 + q * (canonical P).linear 2 0).trace = 0)
    (hs : spinSkew P q = 0) (hd : spinSlope P q ≠ 0) (hg : markGap P q ≠ 0) :
    ∃ (T : M ℂ) (a b c d f u v v' : B ℂ),
      FreeBlocks T ∧ uᵀ = -u ∧ vᵀ = v ∧ v'ᵀ = v' ∧
      T + (canonical P).linear + actC v * anchor + actA a b c d * P + P * spinB f u = 0 ∧
      ∀ H : M ℂ, (H 3 0)ᵀ = H 3 0 →
      ∃ (r : ℂ) (T' T'' : M ℂ) (a' b' c' d' f' j' u' a'' b'' c'' d'' f'' j'' v'' : B ℂ),
        r ≠ 0 ∧ FreeBlocks T' ∧ FreeBlocks T'' ∧ j'ᵀ = j' ∧ u'ᵀ = -u' ∧ j''ᵀ = j'' ∧ v''ᵀ = v'' ∧
        T' + spinAccel P T (actA a b c d) (spinB f u) (actC v) + actC v' * anchor +
           actA a' b' c' d' * P + P * (actB f' j' + spinB 0 u') = 0 ∧
        T'' + markAccel P T T' (actA a b c d) (spinB f u) (actC v) H +
           actC v'' * anchor + actA a'' b'' c'' d'' * P + P * actB f'' j'' = r • Y := by
  obtain ⟨T,a,b,c,d,f,u,v,t,hu,hv,z,sym,tau,gap⟩ := markStationary s hq hR ht hs hd
  obtain ⟨v',J,hv',w⟩ := mark_move s hq hR sym tau
  refine ⟨T,a,b,c,d,f,u,v,v',t,hu,hv,hv',z,?_⟩
  intro H h
  have gy : skewGap Y ≠ 0 := mt (skewGap_zero Y).mp hy
  let r := markGap P q / skewGap Y
  have r0 : r ≠ 0 := div_ne_zero hg gy
  have ry : skewGap (r • Y) = markGap P q := by
    simp only [skewGap,Matrix.smul_apply,smul_eq_mul,← mul_sub]
    exact div_mul_cancel₀ _ gy
  let G := markAccel P T J (actA a b c d) (spinB f u) (actC v) H
  let θ := (spinTrace P q (r • Y) - spinTrace P q G) / spinSlope P q
  obtain ⟨a',b',c',d',f',j',t',hj',z'⟩ := w θ
  have u' : (θ • k : B ℂ)ᵀ = -(θ • k) := by rw [transpose_smul,k_tr,smul_neg]
  let E := markAccel P T (J + θ • spinDir P q) (actA a b c d) (spinB f u) (actC v) H
  have sym' : ((r • Y-E) 3 0)ᵀ = (r • Y-E) 3 0 := by
    rw [← skewGap_zero]
    have m : skewGap (r • Y-E) = skewGap (r • Y) - skewGap E := by
      simp only [skewGap,Matrix.sub_apply]
      abel
    have n : skewGap E = markGap P q := (markAccel_gap t' h _ _ _).trans gap
    rw [m,ry,n,sub_self]
  have tau' : spinTrace P q (r • Y-E) = 0 := by
    have e : E = G + θ • markDelta P q (actA a b c d) (spinB f u) := markAccel_shift ..
    rw [spinTrace_sub,e,spinTrace_angle,markDelta_trace s hq hR t z,
      show θ * spinSlope P q = _ from div_mul_cancel₀ _ hd]
    abel
  obtain ⟨T'',a'',b'',c'',d'',f'',j'',v'',t'',hj'',hv'',g⟩ := span s hq hR sym' tau'
  refine ⟨r,_,T'',a',b',c',d',f',j',θ • k,a'',b'',c'',d'',f'',j'',v'',
    r0,t',t'',hj',u',hj'',hv'',z',?_⟩
  rw [sub_eq_iff_eq_add.mp g]
  unfold E
  abel

#print axioms mark_solve

end SP03.Series.JetFrame
end
