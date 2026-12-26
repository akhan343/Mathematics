module
public import SP03.SymPowerWord
public import SP03.SymPowerScatter

/-! Digit and evaluation rules for moving a sequence of intervals. -/
@[expose] public section
namespace SP03.SymPower
open SymHidden
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

namespace Shift

theorem width_eq (n : ℕ) : width n = base^n := by
  rw [width,Nat.shiftLeft_eq,one_mul,pow_mul]

theorem digit_eq (x j : ℕ) : digit x j = x / base^j % base := by
  rw [digit,Nat.shiftRight_eq_div_pow,pow_mul]

theorem digit_t (x n j : ℕ) : digit (take x n) j = if j < n then digit x j else 0 := by
  rw [take,width_eq,digit_eq,digit_eq]
  split
  · rename_i h
    rw [← Nat.mod_mul_right_div_self,← pow_succ,Nat.mod_mod_of_dvd _ (pow_dvd_pow _ h),
      pow_succ,Nat.mod_mul_right_div_self]
  · rename_i h
    rw [Nat.div_eq_of_lt ((Nat.mod_lt _ (by positivity)).trans_le
      (Nat.pow_le_pow_right (by decide) (le_of_not_gt h))),Nat.zero_mod]

theorem digit_p (x n j : ℕ) : digit (put x n) j = if n ≤ j then digit x (j-n) else 0 := by
  rw [put,Nat.shiftLeft_eq,pow_mul,digit_eq]
  change x * base^n / base^j % base = _
  split
  · rename_i h
    rw [show base^j = base^n*base^(j-n) by rw [← pow_add,Nat.add_sub_of_le h],
        ← Nat.div_div_eq_div_mul,Nat.mul_div_cancel _ (by positivity),digit_eq]
  · rename_i h
    rw [← Nat.mod_mul_right_div_self,← pow_succ,
      Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right (pow_dvd_pow base (lt_of_not_ge h)) x),
      Nat.zero_div]

theorem digit_d (x n j : ℕ) : digit (drop x n) j = digit x (n+j) := by
  rw [drop,digit,digit,Nat.mul_add,Nat.shiftRight_add]

theorem add_of_small {x y n : ℕ} (h : ∀ j < n, digit x j + digit y j < base) :
    ∀ j < n, digit (x+y) j = digit x j + digit y j := by
  intro j hj
  induction j generalizing x y n with
  | zero =>
    rw [digit_eq,pow_zero,Nat.div_one]
    rw [Nat.add_mod,Nat.mod_eq_of_lt (show x%base+y%base<base from h 0 hj)]
    rfl
  | succ j ih =>
    have l : x%base+y%base<base := h 0 (by omega)
    have a : (x+y) >>> 28 = (x >>> 28) + (y >>> 28) := by
      simp only [Nat.shiftRight_eq_div_pow]
      rw [Nat.add_div (by decide : 0 < base)]
      simp [show ¬ base ≤ x%base+y%base from not_le_of_gt l]
      rfl
    rw [digit_next,a,digit_next,digit_next]
    apply ih (n:=n-1) _ (by omega)
    intro i hi
    rw [← digit_next,← digit_next]
    exact h _ (by omega)

theorem segmentSum {K : Type} [CommSemiring K] (f : ℕ → K) {x n k N : ℕ} (h : k+n ≤ N) :
    (∑ j ∈ Finset.range N, f j * digit (put (take x n) k) j) =
    ∑ j ∈ Finset.range n, f (k+j) * digit x j := by
  rw [← Nat.add_sub_of_le h,Finset.sum_range_add,Finset.sum_range_add]
  have z (j : ℕ) (hj : j < k) : digit (put (take x n) k) j = 0 := by
    rw [digit_p,ite_eq_right (by omega)]
  have y (j : ℕ) : digit (put (take x n) k) (k+n+j) = 0 := by
    rw [digit_p,ite_eq_left (by omega),digit_t,ite_eq_right (by omega)]
  rw [Finset.sum_eq_zero (f:=fun j => f j * (digit (put (take x n) k) j : K))
      (s:=Finset.range k) (by
        intro j hj
        rw [z j (Finset.mem_range.mp hj),Nat.cast_zero,mul_zero]),zero_add]
  simp only [y,Nat.cast_zero,mul_zero,Finset.sum_const_zero,add_zero]
  apply Finset.sum_congr rfl
  intro j hj
  rw [digit_p,ite_eq_left (by omega),Nat.add_sub_cancel_left,digit_t,
      ite_eq_left (Finset.mem_range.mp hj)]

variable {a b : ℕ → ℕ} {N n z start lower x : ℕ}

theorem end_le (h : correct a b N n z start lower = true) : start ≤ lanes := by
  induction n generalizing z start lower with
  | zero => simp only [correct,beq_iff_eq] at h; exact h.le
  | succ n ih =>
    have r := ih (Bool.and_eq_true_iff.mp h).2
    omega

theorem move_ok {K : Type} [CommSemiring K] (f : ℕ → K)
    (h : correct a b N n z start lower = true)
    (hx : ∀ i < lanes-start, digit x i ≤ 1024) :
    (∀ j < lower, digit (move n z x) j = 0) ∧
    (∀ j < N, digit (move n z x) j ≤ 1024) ∧
    (∑ j ∈ Finset.range N, f (b j) * digit (move n z x) j) =
    ∑ j ∈ Finset.range (lanes-start), f (a (start+j)) * digit x j := by
  induction n generalizing z start lower x with
  | zero =>
    simp only [correct,beq_iff_eq] at h
    simp [h,move,digit]
  | succ n ih =>
    simp only [correct,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨le,hi⟩,ok⟩,next⟩ := h
    have len_le := end_le next
    obtain ⟨zero,bd,sum⟩ := ih (x:=drop x (len z)) next
      (fun j hj => by rw [digit_d]; exact hx _ (by omega))
    let l := put (take x (len z)) (dst z)
    let r := move n (z >>> 24) (drop x (len z))
    have lz (j : ℕ) (v : j < dst z ∨ dst z+len z ≤ j) : digit l j = 0 := by
      rw [digit_p]
      split
      · rw [digit_t,ite_eq_right (by omega)]
      rfl
    have bounds (j : ℕ) (hj : j < N) : digit l j + digit r j ≤ 1024 := by
      by_cases t : dst z+len z ≤ j
      · rw [lz j (.inr t),zero_add]
        exact bd j hj
      have rz : digit r j = 0 := zero j (by omega)
      rw [rz,add_zero,digit_p]
      split
      · rw [digit_t,ite_eq_left (by omega)]
        exact hx _ (by omega)
      omega
    have add := add_of_small (n:=N) (x:=l) (y:=r)
      (fun j hj => (bounds j hj).trans_lt (by decide))
    rw [move]
    refine ⟨fun j hj => ?_,fun j hj => (add j hj).le.trans (bounds _ hj),?_⟩
    · rw [add j (by omega),lz j (.inl (by omega)),zero j (by omega),add_zero]
    have eq : (∑ j ∈ Finset.range N, f (b j) * digit (l+r) j) =
        (∑ j ∈ Finset.range N, f (b j) * digit l j) + ∑ j ∈ Finset.range N, f (b j) * digit r j := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j hj
      rw [add j (Finset.mem_range.mp hj),Nat.cast_add,mul_add]
    rw [eq,segmentSum (fun j => f (b j)) hi,sum,
      show lanes-start = len z + (lanes-(start+len z)) by omega,Finset.sum_range_add]
    congr 1
    · apply Finset.sum_congr rfl
      intro j hj
      rw [beq_iff_eq.mp (each ok _ (Finset.mem_range.mp hj))]
    · apply Finset.sum_congr rfl
      intro j _
      rw [digit_d,Nat.add_assoc]

end Shift
end SP03.SymPower
end
