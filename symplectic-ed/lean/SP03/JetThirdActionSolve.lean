module
public import SP03.JetThirdActionFrame
public import SP03.JetFrameCube
public import SP03.JetFrameMarkSolve
public import SP03.JetHalfHit

/-! A cubic critical jet at a marked point and a corresponding
third-order ramification of the free ray. -/
@[expose] public section
noncomputable section
namespace SP03.Series.JetFrame
open Matrix DiagPhase DiagPhase.FlowPole
set_option maxHeartbeats 3000000

theorem mark_velocity {D L R : ComplexMat 4} {P Y : M ℂ} {q : B ℂ}
    (f : DiagPole.Frame L R DiagPole.e) (s : Shape P)
    (hd : (P 1 1).det ≠ 0) (ht : (P 1 1).trace ≠ 0) (d : D*R=L*join P)
    (hq : P 2 1 * q = 1) (hR : P 2 2 = 0) (hy : (Y 3 0)ᵀ ≠ Y 3 0)
    (h₀ : ((canonical P).linear 3 2 + q * (canonical P).linear 2 0).trace = 0)
    (hs : spinSkew P q = 0) (hp : spinSlope P q ≠ 0) (hg : markGap P q ≠ 0) :
    ∃ (r : ℂ) (U X : Mat 4 F), r ≠ 0 ∧ critical U X ∧ low (-1) X ∧
      part (-1) X = L * DiagPole.lead ℂ * Rᵀ ∧ low 4 (U-(datum D + mono 3 (r • data L R Y))) := by
  obtain ⟨T,a,b,c,d₀,f₀,u,v,v',h,hu,hv,hv',z,t⟩ := mark_solve s hq hR hy h₀ hs hp hg
  have e := markExtra_sym s h hv' hu (linThird_30 P T) (actA a b c d₀) f₀ v
  obtain ⟨r,T',T'',a',b',c',d',f',j',u',a'',b'',c'',d'',f'',j'',v'',hr,h',h'',hj,hu',hj',hv'',z',z''⟩ :=
    t _ e
  obtain ⟨U,X,k,x,j⟩ := cube f s hd ht d h h' h''
  obtain ⟨U',X',k',x',p,w⟩ := Third.mark_action f d k x j hu hv hv' hj hu' hj' hv'' z z' z''
  exact ⟨r,U',X',hr,k',x',p,w⟩

theorem third_hit {d : Idx 4 → ℂ} {L R V : ComplexMat 4} {P : M ℂ} {q : B ℂ}
    (f : DiagPole.Frame L R DiagPole.e) (s : Shape P)
    (hd : (P 1 1).det ≠ 0) (ht : (P 1 1).trace ≠ 0) (k : diagonal d * R=L*join P)
    (hq : P 2 1 * q = 1) (hR : P 2 2 = 0)
    (h₀ : ((canonical P).linear 3 2 + q * (canonical P).linear 2 0).trace = 0)
    (hs : spinSkew P q = 0) (hp : spinSlope P q ≠ 0) (hg : markGap P q ≠ 0)
    (h : AlgebraicIndependent ℚ (Sum.elim d (flat V)))
    (w : pairing (L * DiagPole.lead ℂ * Rᵀ) V ≠ 0) :
    Hit (ray d V) (-1/3) (L * DiagPole.lead ℂ * Rᵀ) := by
  obtain ⟨Y,y⟩ := data_surj f V
  have hy : (Y 3 0)ᵀ ≠ Y 3 0 := fun t => w (y ▸ (pairing_iff f Y).mpr t)
  obtain ⟨r,U,X,hr,e,l,p,v⟩ := mark_velocity f s hd ht k hq hR hy h₀ hs hp hg
  rw [y] at v
  exact Jet.ramified_hit (a:=3) (b:=1) h hr (by norm_num) (by norm_num) e l p
    (by rw [show (3:ℚ)+1=4 by norm_num]; exact v)

#print axioms mark_velocity
#print axioms third_hit
end SP03.Series.JetFrame
end
