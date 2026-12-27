module
public import RA18.HalfPass
public import RA18.HalfLarge
public import RA18.HalfSeed
public import RA18.HalfIso
public import RA18.HalfPad
public import RA18.HalfScale
@[expose] public section

/-! The unrestricted conjecture and its generalization to every fixed
positive comparison constant reduce to arbitrarily large exactly
half-rank projections with constant diagonal. -/

open Matrix Finset Filter Topology
noncomputable section
namespace RA18.Half
variable {n k N D L : ℕ} {C B : ℝ}

theorem transfer (U : Frame (Fin n) k) (ho : ortho U) (hk : 0 < k) (hn : k < n)
    (hd : k ∣ N) (hN : k < N) (hL : 0 < L) (hf : FlatAt (N*L*n+2*N) B)
    (hb : 0 < B) (hleak : 2*B*((k:ℝ)/N)^2 < 1 - (k:ℝ)/N) :
    Uniform.Wins U (cost N L k B) := by
  have hn' : 0 < N := hk.trans hN
  obtain ⟨A,W,c,g,ha,hw,hw',hc,hl,hg,pull⟩ := seed U ho hk hn hd hn' hL
  let d := Real.sqrt ((k:ℝ)/N)
  let a := Real.sqrt (1-(k:ℝ)/N)
  have hd2 : d^2 = (k:ℝ)/N := Real.sq_sqrt (by positivity)
  have hp : 0 < 1 - (k:ℝ)/N := (by positivity : 0 ≤ 2*B*((k:ℝ)/N)^2).trans_lt hleak
  have ha2 : a^2 = 1-(k:ℝ)/N := Real.sq_sqrt hp.le
  have had : a^2+d^2 = 1 := by rw [ha2,hd2]; ring
  have hk' : k ≤ N*L*n := hn.le.trans (Nat.le_mul_of_pos_left _ (by positivity))
  obtain ⟨S,T,hst,h⟩ := iso hf hk' A ha W hw hw' had c hc g hg
  have hcut : 2*B*d^4 < a^2 := by rw [show d^4 = (d^2)^2 by ring,hd2,ha2]; exact hleak
  obtain ⟨hs,he⟩ := many A ha W c hc g hg had (Real.sqrt_pos.mpr hp) hb hcut S T hst h
  obtain ⟨hm,hgood⟩ := large S hs A ha hl hb he
  have hs' : (both S).card ≤ 2*N+k := by
    have := count_pairs S
    omega
  unfold cost
  apply pull _ (by positivity)
  apply hgood.mono
  gcongr

theorem cofinal (hc : 0 < C) (h : ∃ᶠ D : ℕ in atTop, FlatAt D (C*D)) :
    Uniform.Bound C := by
  intro n k hk hn U ho
  apply limit
  intro L hL
  obtain ⟨N,D,hd,hN,hD,hm,hf,hcut,hc'⟩ := prepare (n := n) hk hL hc h
  have hb : 0 < C*D := by positivity
  exact (transfer U ho hk hn hd hN hL (pad hf hb hm) hb hcut).mono hc'

/-- The direct predicate gives a lower bound of 1/(2 C D) on the
selected least squared singular value at dimensions (2D,D). -/
theorem exact_iff (hc : 0 < C) :
    Uniform.Bound C ↔ ∃ᶠ D : ℕ in atTop, FlatAt D (C*D) := by
  refine ⟨?_,cofinal hc⟩
  intro h
  apply Eventually.frequently
  filter_upwards [eventually_gt_atTop 0] with D hD
  intro V ho _
  rw [show 2*(C*D) = C*((2*D:ℕ):ℝ) by push_cast; ring]
  exact h _ _ hD (by omega) _ ho

theorem sharp_iff (hc : 0 < C) :
    Uniform.Bound C ↔ ∀ ε : ℝ, 0 < ε → ∃ᶠ D : ℕ in atTop, FlatAt D ((C+ε)*D) := by
  constructor
  · intro h ε hε
    apply (exact_iff (by positivity : 0 < C+ε)).mp
    exact fun n k hk hn U ho => (h n k hk hn U ho).mono
      (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
  intro h n k hk hn U ho
  have ht : Tendsto (fun ε : ℝ => (C+ε)*n) (𝓝[>] 0) (𝓝 (C*n)) := by
    simpa [ContinuousWithinAt] using
      (show Continuous (fun ε : ℝ => (C+ε)*n) by fun_prop).continuousWithinAt
        (s := Set.Ioi (0:ℝ)) (x := 0)
  exact (Uniform.closed (U := U)).mem_of_tendsto ht
    (mem_of_superset self_mem_nhdsWithin (fun ε hε =>
      cofinal (add_pos hc hε) (h ε hε) _ _ hk hn U ho))

theorem conjecture_iff : Conjecture ↔ ∀ ε : ℝ, 0 < ε →
    ∃ᶠ D : ℕ in atTop, FlatAt D ((1+ε)*D) :=
  Uniform.all_iff.trans (sharp_iff one_pos)

theorem dichotomy (hc : 0 < C) (hf : ¬ Uniform.Bound C) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ D : ℕ in atTop, ¬ FlatAt D ((C+ε)*D) := by
  rw [sharp_iff hc] at hf
  push Not at hf
  exact hf

#print axioms transfer
#print axioms exact_iff
#print axioms conjecture_iff
#print axioms dichotomy
end RA18.Half
