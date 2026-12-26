module
public import SP03.SymPowerTraceSpread

/-! An outer product of two short columns is evaluated by one integer
multiplication. The first column has stride eight, so all 64 cross
products land in distinct base-2^28 digits. -/
@[expose] public section
namespace SP03.SymPower.Trace
open SymHidden
open SymFourth.Fast (digit_sum)
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

abbrev Small := Fin 8
def lim := 1024 * 1024

theorem total_eq (n : ℕ) (f : ℕ → ℕ) : total n f = ∑ i : Fin n, f i.val := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total,ih,Fin.sum_univ_castSucc]; rfl

def spaced (g : Small → ℕ) (n : ℕ) := ∑ i : Small, g i * (1 <<< (28*(n*i.val)))

theorem outer (a b : Small → ℕ) (ha : ∀ i, a i ≤ 1024) (hb : ∀ i, b i ≤ 1024)
    (s : ℕ) (hs : s < 96) :
    digit (spaced a 8 * spaced b 1) s ≤ lim ∧ ∀ i j : Small, s = 8*i.val+j.val →
      digit (spaced a 8 * spaced b 1) s = a i * b j := by
  let f (i j : Small) := (a i * b j) * (1 <<< (28*(8*i.val+j.val)))
  have e : spaced a 8 * spaced b 1 = ∑ i, ∑ j, f i j := by
    simp only [spaced,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    dsimp only [f]
    rw [one_mul,Nat.shiftLeft_eq,Nat.shiftLeft_eq,Nat.shiftLeft_eq,
        mul_add 28,pow_add]
    ring
  have scale (i j : Small) (t : ℕ) (ht : t < 96) :
      digit (f i j) t = if 8*i.val+j.val=t then a i * b j else 0 := by
    let w := 1 <<< (28*(8*i.val+j.val))
    have c : a i*b j ≤ lim := Nat.mul_le_mul (ha i) (hb j)
    have z : ∀ k < 96, digit w k ≤ 1 := by
      intro k _
      unfold w; rw [SymCubic.digit_pow]
      split <;> omega
    have h := SymWord.digit_add_mul (x:=0) (a:=0) (c:=a i*b j)
      (fun i _ => by simp [digit]) z (by unfold lim at c; unfold base; omega) t ht
    have x : digit (f i j) t = a i*b j * digit w t := by
      simpa only [f,w,zero_add,show digit 0 t = 0 by simp [digit]] using h
    rw [x]; unfold w; rw [SymCubic.digit_pow]
    split <;> simp
  have bound (i j : Small) (t : ℕ) (ht : t < 96) : digit (f i j) t ≤ lim := by
    rw [scale i j t ht]
    split
    · exact Nat.mul_le_mul (ha i) (hb j)
    exact Nat.zero_le _
  have inner (i : Small) := digit_sum (f i) (bound i) (by decide)
  have full := digit_sum (fun i => ∑ j, f i j)
    (fun i t ht => (inner i t ht).2) (by decide) s hs
  rw [e,full.1]
  have spot (i j : Small) (h : s=8*i.val+j.val) :
      ∑ r, digit (∑ k, f r k) s = a i*b j := by
    rw [Finset.sum_eq_single i]
    · rw [(inner i _ hs).1,Finset.sum_eq_single j,scale i j s hs,ite_eq_left h.symm]
      · intro k _ ne
        have diff : k.val ≠ j.val := fun e => ne (Fin.ext e)
        rw [scale _ _ _ hs,ite_eq_right (show 8*i.val+k.val ≠ s by omega)]
      simp
    · intro r _ ne
      have diff : r.val ≠ i.val := fun e => ne (Fin.ext e)
      rw [(inner r _ hs).1]
      apply Finset.sum_eq_zero
      intro k _
      rw [scale _ _ _ hs,ite_eq_right (show 8*r.val+k.val ≠ s by omega)]
    simp
  refine ⟨?_,spot⟩
  by_cases h : s < 64
  · let i : Small := ⟨s/8,by omega⟩
    let j : Small := ⟨s%8,by omega⟩
    rw [spot i j (Nat.div_add_mod _ _).symm]
    exact Nat.mul_le_mul (ha i) (hb j)
  refine (Finset.sum_eq_zero (fun i _ => ?_)).le.trans (Nat.zero_le _)
  rw [(inner i _ hs).1]
  apply Finset.sum_eq_zero
  intro j _
  rw [scale _ _ _ hs,ite_eq_right (show 8*i.val+j.val ≠ s by omega)]

#print axioms outer
end SP03.SymPower.Trace
end
