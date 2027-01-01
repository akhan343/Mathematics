module

public import MF31.CircMat
public import MF31.CircCheck

/-! All real circulant P²-matrices of order five are positively stable. -/
@[expose] public section

namespace MF31.Circ
open Code Code.Form Five Matrix
noncomputable section

set_option maxRecDepth 16000
set_option maxHeartbeats 12000000

def value {α : Type} [Add α] [Sub α] [Mul α] [∀ n : ℕ, OfNat α n]
    (a b c d e : α) : α :=
  cert a (mp a b c d e) (mq a b c d e) (mD a b c d e) (mE a b c d e)
    (mg a b c d e) (mh a b c d e) (mr a b c d e) (mR a b c d e) (mS a b c d e)
    (mT a b c d e) (mU a b c d e) (mV a b c d e) (mK a b c d e)

def form : Form := value (var 0) (var 1) (var 2) (var 3) (var 4)

theorem cert_zero (a b c d e : ℝ) (ha : 0 < a) : value a b c d e = 0 := by
  exact prove_zero form (by decide +kernel) (by decide +kernel)
    (2^160) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    a b c d e ha

theorem ratio (a b c d e : ℝ) (h : IsP2 (mat a b c d e)) :
    a * mg a b c d e <
      (mp a b c d e + mq a b c d e) * (mD a b c d e + mE a b c d e) := by
  obtain ⟨ha,hp,hq,hD,hE,hg,hh⟩ := minor_pos _ _ _ _ _ h.1
  have h2 := h.2
  rw [square_mat] at h2
  obtain ⟨hr,hR,hS,hT,hU,hV,_⟩ := minor_pos _ _ _ _ _ h2
  by_contra! hk
  have hK : 0 ≤ mK a b c d e := sub_nonneg.mpr hk
  have hp' : 0 < value a b c d e :=
    cert_pos _ _ _ _ _ _ _ _ _ _ _ _ _ _ ha hp hq hD hE hg hh hr hR hS hT hU hV hK
  exact hp'.ne' (cert_zero a b c d e ha)

theorem stable_circulant_five (f : Fin 5 → ℝ) (h : IsP2 (circulant f)) :
    Stable (circulant f) := by
  rw [mat_eq] at h ⊢
  apply (stable_iff_ratio _ h).mpr
  obtain ⟨h1,h2,h3,h4⟩ := coeff_mat (f 0) (f 1) (f 2) (f 3) (f 4)
  rw [h1,h2,h3,h4]
  linarith only [ratio _ _ _ _ _ h]

end
end MF31.Circ

#print axioms MF31.Circ.stable_circulant_five
