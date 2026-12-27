module
public import RA18.HalfCancel
public import RA18.HalfSmall
@[expose] public section
open Matrix Finset
noncomputable section
namespace RA18.Half

/-- If the auxiliary leakage is sufficiently small, a well-conditioned
selection must omit at least as many main pairs as the initial rank. -/
theorem many {M N k : ℕ} {a d B : ℝ}
    (U : Frame (Fin M) k) (ho : ortho U)
    (W : Frame (Fin N) k) (c : Fin M → ℝ) (hc : ∀ i, (U * Uᵀ) i i = (c i)^2)
    (g : Fin M → Fin N) (hg : groups c g d) (had : a^2 + d^2 = 1)
    (ha : 0 < a) (hb : 0 < B) (hcut : 2*B*d^4 < a^2)
    (S : Finset (Fin M × Bool)) (T : Finset (Aux N))
    (hst : S.card + T.card = M+2*N)
    (hw : ∀ x y z w, Uᵀ *ᵥ x = 0 →
      x ⬝ᵥ x + y ⬝ᵥ y + z ⬝ᵥ z + w ⬝ᵥ w ≤ B *
        ((∑ p ∈ S, (main c g x y p)^2) + ∑ p ∈ T, (aux W a d y z w p)^2)) :
    k ≤ (miss S).card ∧
      ∀ x, Uᵀ *ᵥ x = 0 → x ⬝ᵥ x ≤ B * ∑ p ∈ S, (x p.1)^2 := by
  constructor
  · by_contra! hf
    have hs : (both S).card + T.card < 2*N+k := by
      have := count_pairs S
      omega
    obtain ⟨y,z,w,hy,hz,hp,he⟩ := small S T hs W g ha
    obtain ⟨x,hx,hx'⟩ := cancel U ho c hc g hg had S y z w hy he
    have ht := hw x y z w hx
    rw [sum_eq_zero (s := T) (f := fun p => (aux W a d y z w p)^2)
      (fun p h => by rw [hz p h]; norm_num),add_zero] at ht
    have hm := mul_lt_mul_of_pos_right hcut hp
    have hu := mul_le_mul_of_nonneg_left ht (sq_nonneg a)
    have hv := mul_le_mul_of_nonneg_left hx' hb.le
    linarith only [hu,hv,hm,mul_nonneg (sq_nonneg a) (self_nn x)]
  · intro x hx
    have ht := hw x 0 0 0 hx
    have he (p : Aux N) : aux W a d 0 0 0 p = 0 := by
      rcases p with ⟨i|i,b⟩ <;> simp [aux]
    simpa [he,main] using ht

#print axioms many
end RA18.Half
