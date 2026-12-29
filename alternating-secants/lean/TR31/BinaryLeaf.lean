module
public import TR31.Geometry

/-! A numerical leaf for a list of groups of coordinate exterior products. -/

@[expose] public section
noncomputable section
namespace TR31.Binary
open exteriorPower

def columns (G : List (List ℕ)) : List (ℕ × ℕ) :=
  (G.zipIdx.map fun (b,i) => b.map fun a => (i,a)).flatten

def support (n x : ℕ) := Finset.univ.filter fun k : Fin n => x.testBit k.val

def tail (x : ℕ) := x % 2^x.log2

/-- Read slots from the highest occupied position downwards. -/
def slot : (p n : ℕ) → [NeZero n] → ℕ → Fin p → Fin n
  | 0, _, _, _ => Fin.elim0
  | p+1, n, _, x => Fin.cons (Fin.ofNat n x.log2) (slot p n (tail x))

def Independent (p n : ℕ) [NeZero n] (G : List (List ℕ)) : Prop :=
  ∃ g : ℕ → Fin n → Fin n → ℂ, LinearIndependent ℂ
    (fun i : Fin (columns G).length =>
      ιMulti ℂ p (g (columns G)[i.val].1 ∘ slot p n (columns G)[i.val].2))

variable {p n : ℕ} [NeZero n]

lemma slot_range (x : ℕ) (hx : x < 2^n) (hp : (support n x).card = p)
    (k : Fin n) : (∃ j, slot p n x j = k) ↔ x.testBit k.val := by
  have sm (a : ℕ) (i : Fin n) : i ∈ support n a ↔ a.testBit i.val := by simp [support]
  induction p generalizing x with
  | zero =>
    have he := Finset.card_eq_zero.mp hp
    rw [← sm,he]
    simp
  | succ p ih =>
    have hn : x ≠ 0 := by
      rintro rfl
      simp [support] at hp
    have hl := (Nat.log2_lt hn).mpr hx
    let u := Fin.ofNat n x.log2
    have hu : u.val = x.log2 := Nat.mod_eq_of_lt hl
    have hm : u ∈ support n x := by rw [sm,hu]; exact Nat.testBit_log2 hn
    have he : support n (tail x) = (support n x).erase u := by
      ext i
      rw [sm,tail,Nat.testBit_mod_two_pow, Bool.and_eq_true,decide_eq_true_eq,
        Finset.mem_erase,sm,Ne,Fin.ext_iff,hu]
      by_cases hi : x.testBit i.val = true
      · have h : i.val ≤ x.log2 := (Nat.le_log2 hn).mpr (by
          by_contra! e
          rw [Nat.testBit_lt_two_pow e] at hi
          contradiction)
        simp only [hi, and_true]
        omega
      · simp [hi]
    have htx : tail x < 2^n :=
      (Nat.mod_lt _ (pow_pos (by decide) _)).trans_le (Nat.pow_le_pow_right (by decide) hl.le)
    have htc : (support n (tail x)).card = p := by rw [he,Finset.card_erase_of_mem hm,hp]; rfl
    rw [slot,Fin.exists_fin_succ,Fin.cons_zero]
    simp only [Fin.cons_succ]
    have hk : (∃ j, slot p n (tail x) j = k) ↔ (tail x).testBit k.val = true := ih _ htx htc
    rw [hk,← sm,he,Finset.mem_erase,← sm]
    change u = k ∨ k ≠ u ∧ k ∈ support n x ↔ _
    by_cases h : k = u
    · subst k; simp [hm]
    · simp [h,Ne.symm h]

#print axioms slot_range
end TR31.Binary
