module
public import RA18.Envelope
public import RA18.Residual
public import RA18.TracePair
public import RA18.ThreeBridge
@[expose] public section

/-! From one compact scalar inequality to the full weighted three-column estimate. -/
open Matrix Finset
noncomputable section
namespace RA18.Adapt

theorem reduction (cert : ∀ z t l : ℝ, 0.2 ≤ z → z ≤ 0.231 → 0.03 ≤ t →
    t ≤ 0.3 → 0.03 ≤ l → l ≤ 0.3 → 0 < poly z t l) : Three.SixAt 0.8 := by
  intro U ho w hw hs
  by_contra! hbad
  let P := U*Uᵀ
  have htr : P.trace = 3 := by
    unfold P
    rw [trace_mul_comm,show Uᵀ * U = 1 from ho]
    simp
  have hp (i) : P i i < w i + env 0.2 (w i) := by
    have hi := Anchor.pivot U ho w hw (by linarith) hbad i
    rw [hs,show (1:ℝ)-0.8 = 0.2 by norm_num] at hi
    exact hi
  obtain ⟨z,hz,hu,i,hi,hj,hall,h0⟩ := touch P w htr hw hs hp
  have hwide (k) := weight_range _ _ hz.le hu (hw k) (h0 k) (hall k)
  obtain ⟨L,v,hy,h2,htr',hv,hsv,hb,hbound⟩ :=
    Three.residual U ho w hw hs hbad z hz.le i hi hj
  let D := {k // k ≠ i}
  have hn : Fintype.card D = 5 := by
    simp [D,Fintype.card_subtype_compl]
  obtain ⟨has,j,hscore⟩ := TracePair.bound hn L hy h2 htr' v hv hb
  apply trace_loss (fun k => L k k) v (fun k : D => w k.val) hz.le hu
    (fun k => hwide k.val) htr' hsv _ _ hn (TracePair.a L v) (fun _ => rfl) has j hscore
  · intro k
    obtain ⟨h1,h2',h3⟩ := hbound k
    exact ⟨h1,h2',h3.trans (major_mono hz.le (hwide k.val).1 (hwide k.val).2 (hwide i).1)⟩
  · intro k l hne
    obtain ⟨ht,ht'⟩ := hwide k.val
    obtain ⟨hl,hl'⟩ := hwide l.val
    have ht0 : 0 < z := by linarith
    have ht1 := two P w z htr hw hs ht0 hj k.val l.val (mt Subtype.ext hne)
    exact strict_loss hz.le hu ht ht' hl hl' ht1 (cert _ _ _ hz.le hu ht ht' hl hl')

#print axioms reduction
end RA18.Adapt
