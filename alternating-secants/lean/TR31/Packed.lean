module

public import TR31.Small

/-! Middle coefficient of a base-B product. All inequalities and the
absence of carries are proved before doing any numerical checks. -/
@[expose] public section
namespace TR31.Small
def radix : ℕ := 2^32
def up (a : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => up a n + a n * radix ^ n
def down (a : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => down a n * radix + a n

lemma up_bound {a : ℕ → ℕ} (ha : ∀ i, a i < 256) (n : ℕ) :
    up a n * radix ≤ 256 * radix^n := by
  induction n with
  | zero => simp [up]
  | succ n ih =>
    rw [up,add_mul,pow_succ]
    have ha' : a n ≤ 255 := Nat.le_of_lt_succ (ha n)
    have hu := Nat.mul_le_mul_right (radix^n) ha'
    apply le_trans (Nat.add_le_add ih (Nat.mul_le_mul_right radix hu))
    have hh : 256 ≤ radix := by decide
    calc
      _ ≤ radix*radix^n + 255*radix^n*radix := Nat.add_le_add_right
        (Nat.mul_le_mul_right _ hh) _
      _ = _ := by ring

lemma split_product {a b : ℕ → ℕ} (ha : ∀ i, a i < 256) (hb : ∀ i, b i < 256)
    (n : ℕ) : ∃ r q : ℕ, r*radix ≤ n*65536*radix^n ∧
    up a n * down b n * radix =
      r + radix^n * (sumN (fun i => a i * b i) n + radix*q) := by
  induction n with
  | zero => exact ⟨0,0,by simp [up,down,sumN]⟩
  | succ n ih =>
    obtain ⟨r,q,hr,hq⟩ := ih
    refine ⟨r*radix + up a n * radix * b n,q + a n * down b n,?_,?_⟩
    · have h : up a n * radix * b n ≤ 65536 * radix^n := by
        apply le_trans (Nat.mul_le_mul (up_bound ha n) (hb n).le)
        exact le_of_eq (by ring)
      rw [pow_succ,← mul_assoc]
      apply Nat.mul_le_mul_right
      rw [add_mul n 1,one_mul,add_mul]
      exact Nat.add_le_add hr h
    · rw [up,down,sumN,pow_succ]
      linear_combination (norm := ring) radix * hq

lemma small_sum {a b : ℕ → ℕ} (ha : ∀ i, a i < 256) (hb : ∀ i, b i < 256)
    (n : ℕ) : sumN (fun i => a i * b i) n ≤ n*65536 := by
  induction n with
  | zero => simp [sumN]
  | succ n ih =>
    rw [sumN,Nat.succ_mul]
    exact Nat.add_le_add ih (Nat.mul_le_mul (ha n).le (hb n).le)

def middle (u v n : ℕ) := (u*v*radix / radix^n) % radix

theorem middle_eq {a b : ℕ → ℕ} (ha : ∀ i, a i < 256) (hb : ∀ i, b i < 256)
    (n : ℕ) (hn : n < 65536) :
    middle (up a n) (down b n) n = sumN (fun i => a i * b i) n := by
  obtain ⟨r,q,hr,hq⟩ := split_product ha hb n
  have hc : n*65536 < radix := by unfold radix; omega
  have hp : 0 < radix^n := pow_pos (by decide) _
  have hl : r < radix^n := by
    have he := lt_of_le_of_lt hr (Nat.mul_lt_mul_of_pos_right hc hp)
    rw [mul_comm radix] at he
    exact Nat.lt_of_mul_lt_mul_right he
  rw [middle,hq,Nat.add_mul_div_left _ _ hp,Nat.div_eq_of_lt hl,zero_add,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (lt_of_le_of_lt (small_sum ha hb n) hc)]

def packTest (A B : Table) (L U : ℕ → ℕ) (m : ℕ) : Bool :=
  allN (fun i => up (A i) m == L i) m &&
  allN (fun j => down (fun k => B k j) m == U j) m &&
  allN (fun i => allN (fun j => middle (L i) (U j) m % 251 == if i = j then 1 else 0) m) m

theorem pack_sound (A B L U : ℕ → ℕ) {m : ℕ} (hm : m < 65536)
    (h : packTest (unpack A) (unpack B) L U m = true) :
    productTest (unpack A) (unpack B) m = true := by
  simp only [packTest, Bool.and_eq_true,allN_iff,beq_iff_eq] at h
  simp only [productTest,allN_iff,beq_iff_eq]
  intro i j
  have hu (a : ℕ → ℕ) (i j : ℕ) : unpack a i j < 256 := Nat.mod_lt _ (by decide)
  rw [← middle_eq (a := unpack A i) (b := fun k => unpack B k j) (hu _ _)
    (fun k => hu _ k _) m hm,h.1.1 i,h.1.2 j]
  exact h.2 i j
end TR31.Small

namespace TR31.Small

theorem split_test (f : ℕ → Bool) (u v : ℕ)
    (ha : allN f u = true) (hb : allN (fun i => f (i+u)) v = true) :
    allN f (u+v) = true := by
  rw [allN_iff] at *
  intro i
  by_cases h : i.val < u
  · exact ha ⟨i,h⟩
  · simpa [Nat.sub_add_cancel (le_of_not_gt h)] using hb ⟨i.val-u,by omega⟩

end TR31.Small
