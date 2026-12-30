import KE01.FastEmbedRates
import KE01.FastEmbedSetup

/-! # A fast oblivious embedding with explicit failure probability

The same distribution works for any fixed orthonormal frame of rank at most
the supplied budget. It first pads to the next power of two, applies a
random sign diagonal and an unnormalized Walsh transform, then discards
unselected rows. Overflow produces zero. The output guarantee is one-sided,
and the deterministic upper bound holds on all draws including overflow.
-/
noncomputable section
open Matrix Finset
open scoped Classical
namespace KE01.FastEmbed
open Stack TracePower
variable {m k t L : ℕ}

def missed (Q : Rect m t) (k L : ℕ) (w : Ω m) :=
  ¬ selected w.2 ≤ width m k L ∨ deviation (frame Q w.1) k L w.2

theorem frame_iso (Q : Rect m t) (hQ : Qᵀ * Q = 1) (s : Bits (order m)) (x : Vec t) :
    len2 (frame Q s *ᵥ x) = order m * len2 x := by
  rw [frame, ← mulVec_mulVec, spread_len, frame_len hQ]

theorem missed_mass (Q : Rect m t) (hQ : Qᵀ * Q = 1) (htk : t ≤ k) (htm : t ≤ m)
    (hm : m ≤ 2^L) (hL : 10 ≤ L) :
    mass (law m k L) (missed Q k L) ≤ 1/(10^8*(L:ℝ)^6) := by
  have h := loss_nn L
  unfold law
  refine (mass_branch _ _ (spikes Q L) _ (add_nonneg h h) ?_).trans ?_
  · intro s hs
    refine (mass_or _ (fun z => ¬ selected z ≤ width m k L)
      (deviation (frame Q s) k L)).trans (add_le_add (overflow_mass k hm hL) ?_)
    apply deviation_mass _ (order_pos m) (order_bound hm) (htm.trans hm) hL _
      (frame_iso Q hQ s)
    exact fun i => (rows_small Q hs i).trans
      (mul_le_mul_of_nonneg_left (by exact_mod_cast htk) (by positivity))
  · refine (add_le_add (spikes_mass Q hQ htm hm hL) le_rfl).trans ?_
    have hl : 0 < (L:ℝ) := by exact_mod_cast (show 0 < L by omega)
    unfold loss
    field_simp
    norm_num

theorem success (Q : Rect m t) (hQ : Qᵀ * Q = 1) (hm : m ≤ 2^L) (hL : 10 ≤ L)
    (w : Ω m) (hw : ¬ missed Q k L w) (x : Vec t) :
    len2 x / 2 ≤ len2 ((R m k L w) *ᵥ (Q *ᵥ x)) := by
  have hz : selected w.2 ≤ width m k L := not_not.mp (not_or.mp hw).1
  rw [R, ← mulVec_mulVec, pick_len _ hz, mulVec_mulVec]
  exact keep_lower (frame Q w.1) (order_pos m) (order_bound hm) hL
    (frame_iso Q hQ w.1) k w.2 (not_or.mp hw).2 x

/-- Fast finite oblivious embedding. See `total`, `upper`, `fwd_val`,
`adj_val`, `fwd_cost` and `adj_cost` for its other guarantees. -/
theorem lower (Q : Rect m t) (hQ : Qᵀ * Q = 1) (htk : t ≤ k) (htm : t ≤ m)
    (hm : m ≤ 2^L) (hL : 10 ≤ L) :
    ∃ bad : Finset (Ω m), (∑ w ∈ bad, (law m k L).mass w) ≤ 1/(10^8*(L:ℝ)^6) ∧
    ∀ w ∉ bad, ∀ x : Vec t, len2 x / 2 ≤ len2 ((R m k L w) *ᵥ (Q *ᵥ x)) := by
  refine ⟨univ.filter (missed Q k L), ?_, ?_⟩
  · rw [← mass_filter]
    exact missed_mass Q hQ htk htm hm hL
  · intro w hw
    exact success Q hQ hm hL w (by simpa only [mem_filter, mem_univ, true_and] using hw)

/-- The good event in fact gives a two-sided energy comparison up to the
known mean retained size. The matrix used in the algorithm is unscaled. -/
theorem distortion (Q : Rect m t) (hQ : Qᵀ * Q = 1) (hm : m ≤ 2^L) (hL : 10 ≤ L)
    (w : Ω m) (hw : ¬ missed Q k L w) (x : Vec t) :
    let c := rate (order m) k L * order m
    c * (len2 x / 2) ≤ len2 ((R m k L w) *ᵥ (Q *ᵥ x)) ∧
    len2 ((R m k L w) *ᵥ (Q *ᵥ x)) ≤ c * (3 * len2 x / 2) := by
  intro c
  have hz : selected w.2 ≤ width m k L := not_not.mp (not_or.mp hw).1
  have hdev : ¬ deviation (frame Q w.1) k L w.2 := (not_or.mp hw).2
  have hc : 0 < c := lt_of_lt_of_le zero_lt_one (mean_ge k (order_pos m) (order_bound hm) hL)
  have h := control ((rates (order m) k L).symm (normalized (frame Q w.1)) w.2)
    (by omega : 0 < 10*L) (le_of_not_gt hdev) x
  rw [unscaled_error _ (order_pos m) (frame_iso Q hQ w.1), abs_le] at h
  rw [R, ← mulVec_mulVec, pick_len _ hz, mulVec_mulVec]
  change c * (len2 x / 2) ≤ (∑ i, if w.2 i then ((frame Q w.1 *ᵥ x) i)^2 else 0) ∧ _
  rw [← le_inv_mul_iff₀ hc, ← inv_mul_le_iff₀ hc]
  unfold c frame at *
  constructor <;> linarith

end KE01.FastEmbed
