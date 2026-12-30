import KE01.ChainTrace

/-! # Probability of simultaneous success in an adaptive trial -/

noncomputable section
open Matrix Finset
namespace KE01.TracePower.Trial
open KE01.Stack
variable {Ω : Type} [Fintype Ω] {n i j : ℕ} (D : Trial n)

private theorem fixed_kernel {Λ : Type} [Fintype Λ] {p q : History Ω} {r : Ω → History Λ}
    (h : Dominated q p) : Dominated (branch q r) (branch p r) :=
  h.branch_mono (fun _ _ => le_rfl)

theorem endLaw_mono {p q : History Ω} (h : Dominated q p) (Y : Mat n) (Q : Ω → Mat n)
    (L t : ℕ) (P : Ω × RowOutcome L n → Mat n) (a f : ℝ) :
    Dominated (endLaw q Y Q L t P a f) (endLaw p Y Q L t P a f) := by
  unfold endLaw
  apply fixed_kernel
  exact fixed_kernel h

theorem interiorLaw_mono {p q : History Ω} (h : Dominated q p) (A Y : Mat n) (V : Layer Ω n)
    (Q : Ω → Mat n) (L t : ℕ) (P : Ω × RowOutcome L n → Mat (n+n)) (a g f : ℝ) :
    Dominated (interiorLaw q A Y V Q L t P a g f) (interiorLaw p A Y V Q L t P a g f) := by
  unfold interiorLaw edgeLaw
  apply fixed_kernel
  exact fixed_kernel h

set_option maxHeartbeats 800000 in
theorem terminal_valid {p : Tape Ω} {z : D.EndInput Ω} {r : ℕ}
    (h : D.Alive p r) (hz : D.EndReady p j z) :
    D.Certified (D.terminal p j z) D.T j (r+6) := by
  obtain ⟨q,hdom,hm,hpass⟩ := h.live
  have hs : D.R * sv D.A D.k^2 ≤ 4*D.up j :=
    (D.up_tail j).trans (le_mul_of_one_le_left (D.up_pos j).le (by norm_num))
  obtain ⟨q',hdom',hm',hU,hgood⟩ := terminal_step D.Rgt.le D.cover D.top_matrix
    D.hk hs q z.Q z.P (D.up_pos j) (D.endRoot_sq j) D.ht
    (fun w hw => hz.1 w (hpass w hw))
    (fun w hw ha => hz.2 w (hpass _ hw) ha) D.hs' D.hL D.hn' D.floor_spec.1
    D.floor_spec.2 D.floor_n
  constructor
  · exact (end_total p.law (D.X D.T) z.Q D.L (5*D.L) z.P (D.endRoot j) (tiny n)).trans h.full
  · intro w hw
    exact ⟨fun i hi hi' => (not_lt_of_ge hi hi').elim,terminal_slots _ hw.2.2⟩
  refine ⟨q',hdom'.trans (endLaw_mono hdom (D.X D.T) z.Q D.L (5*D.L) z.P
    (D.endRoot j) (tiny n)),?_,?_,?_⟩
  · exact D.add_loss (s := 6) hm (by simpa using hm')
  · rw [shift,ite_eq_right (lt_irrefl _),D.top_ratio]
    exact hU
  intro w hw
  exact ⟨hpass _ (hgood w hw).1,hU.point _ hw,(hgood w hw).2.1⟩

set_option maxHeartbeats 500000 in
theorem inner_valid {p : Stage Ω n} {z : D.InnerInput Ω} {r : ℕ}
    (hi : i < D.T) (h : D.Certified p (i+1) 0 r) (hz : D.InnerReady p i z) :
    D.Certified (D.inner p i z) i 0 (r+5) := by
  obtain ⟨q,hdom,hm,hV,hpass⟩ := h.live
  rw [D.zero_shift _ hi,← D.next hi] at hV
  obtain ⟨q',hdom',hm',hU,_,hgood⟩ := interior_step D.Rgt.le D.cover (D.prev hi) q p.U hV
    z.Q z.P (D.shift_pos i) (D.ge_one _) (D.ge_one _) (D.innerRoot_sq i) D.ht
    (fun w hw => hz.1 w (hpass w hw))
    (fun w hw ha => hz.2 w (hpass _ hw) ha) D.hs D.hL D.hn D.floor_spec.1 D.floor_spec.2
    (D.interior_cap_pos i) (D.budget i)
  constructor
  · exact (interior_total p.law D.A (D.X (i+1)) p.U z.Q D.L (5*D.L) z.P (D.innerRoot i) (D.γ i) (tiny n)).trans h.full
  · intro w hw
    let U := (D.inner p i z).U
    let W := earlier p.U D.L
    exact D.suffix_cons (h.slots w.1.1 hw.1) (edgeSlots U W D.A (D.X (i+1)) w)
      ((edgeSlots_cast U W D.A (D.X (i+1)) w).le.trans hw.2.2.2) hi
  refine ⟨q',hdom'.trans (interiorLaw_mono hdom D.A (D.X (i+1)) p.U z.Q D.L
    (5*D.L) z.P (D.innerRoot i) (D.γ i) (tiny n)),?_,?_,?_⟩
  · exact D.add_loss (s := 5) hm (by simpa using hm')
  · rw [X,ite_eq_left hi,D.zero_shift i hi.le]
    exact hU
  intro w hw
  have ht := (hgood w hw).2.1
  rw [D.next hi] at ht
  exact ⟨hpass _ (hgood w hw).1,hU.point _ hw,ht,(hgood w hw).2.2⟩

end KE01.TracePower.Trial
