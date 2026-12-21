module
public import SP03.DiagPoleMatch
public import SP03.DiagPoleCount

/-! All sixteen marked eigenlines are attained by poles, permitting a separate independent deformation for each line. -/
@[expose] public section
noncomputable section
namespace SP03.Series.DiagPole
open Matrix Gauge.Plane.Pole
set_option maxHeartbeats 2500000

open AlgBridge Triple
variable {d : I → ℂ} {W : M ℂ}

theorem mirror_family (d : I → ℂ) (t g : ℂ) :
    mirror (family d e t 1 g 0) = family d (-e) t 1 g 0 := by
  rw [family,family,blocks_lift d Complex.I_mul_I,
    blocks_lift d (show -e * -e= -1 by rw [neg_mul_neg,Complex.I_mul_I])]
  ext i j
  cases i <;> cases j <;> simp [mirror,parity]

theorem realized_point (v : AlgebraicIndependent ℚ d) (w : AlgBridge.Choices) :
    Realizes d (point d w) := by
  obtain ⟨b,c,r,s⟩ := w
  have z := realized_family v (sq_sign r) (show phaseBit s ^ 2= -1 by rw [sq,sq_phase])
  have h : Realizes d (family d (phaseBit c) (signBit r) 1 (phaseBit s) 0) := by
    cases c
    · have t := z.reflect
      rw [mirror_family] at t
      simpa only [phaseBit,signBit,↓reduceIte,neg_one_mul,Bool.false_eq_true,e] using t
    simpa only [phaseBit,signBit,↓reduceIte,one_mul,e] using z
  cases b
  · exact h
  exact h.tr

theorem Realizes.independent (r : Realizes d W) (g : F ≃+* ℂ) :
    ∃ U X : M F, over (diagonal d) U ∧ AlgebraicIndependent ℚ (flat (g.mapMatrix U)) ∧
      critical U X ∧ low (-1) X ∧ part (-1) X = W := by
  obtain ⟨E,N,Z,c,l,k⟩ := r
  obtain ⟨U,X,y,a,h,b⟩ := DiagonalLoss.perturb g 1 c
  have p := over_quad (diagonal d) E N
  rw [shrinking,shrink2] at p
  rw [low_iff] at h b
  simp only [part_sub,sub_eq_zero] at h b
  exact ⟨U,X,⟨low_iff.mpr (fun q j => (h q (by linarith)).trans (low_iff.mp p.1 q j)),
    (h 0 one_pos).trans p.2⟩,a,y,low_iff.mpr (fun q j =>
      (b q (by linarith)).trans (low_iff.mp l q j)),(b _ (by norm_num)).trans k⟩

theorem marked_poles (v : AlgebraicIndependent ℚ d) (g : F ≃+* ℂ)
    {P : Submodule ℂ (M ℂ)} (a : P ∈ markedLines d) :
    ∃ W : M ℂ, line W=P ∧ Realizes d W ∧ ∃ U X : M F,
      over (diagonal d) U ∧ AlgebraicIndependent ℚ (flat (g.mapMatrix U)) ∧
        critical U X ∧ low (-1) X ∧ part (-1) X=W ∧ ¬low 0 X := by
  rw [lines_range v] at a
  obtain ⟨w,rfl⟩ := a
  have r := realized_point v w
  obtain ⟨U,X,o,i,c,l,k⟩ := r.independent g
  refine ⟨_,rfl,r,U,X,o,i,c,l,k,?_⟩
  intro q
  have z := k.symm.trans (low_iff.mp q _ (by norm_num))
  have p := (point_valid v (sq_phase w.2.1) (sq_sign w.2.2.1) (sq_phase w.2.2.2)).1
  exact (turn_direction w.1 p).nz z

def attained (d : I → ℂ) (g : F ≃+* ℂ) :=
  {P ∈ markedLines d | ∃ U X : M F,
    over (diagonal d) U ∧ AlgebraicIndependent ℚ (flat (g.mapMatrix U)) ∧
    critical U X ∧ low (-1) X ∧ ¬low 0 X ∧ line (part (-1) X) = P}

theorem sixteen (v : AlgebraicIndependent ℚ d) (g : F ≃+* ℂ) :
    (attained d g).ncard = 16 := by
  have h : attained d g = markedLines d := by
    ext P
    refine ⟨fun j => j.1,fun a => ⟨a,?_⟩⟩
    obtain ⟨W,rfl,_,U,X,o,i,c,l,k,q⟩ := marked_poles v g a
    exact ⟨U,X,o,i,c,l,q,by rw [k]⟩
  rw [h,marked_count v]

end SP03.Series.DiagPole
end
