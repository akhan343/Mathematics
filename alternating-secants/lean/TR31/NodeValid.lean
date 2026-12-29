module
public import TR31.NodeCheck
public import TR31.NodeCoordinate

/-! # Verifying lists of distinct coordinate masks with fixed support size -/
@[expose] public section
namespace TR31.Node
open Binary (support)
variable {a n x : ℕ}

lemma bits_card (h : bits a x = true) (hx : x < 2^n) :
    (support n x).card = a := by
  induction a generalizing x with
  | zero =>
    simp [bits] at h
    simp [h,support]
  | succ a ih =>
    simp only [bits,Bool.and_eq_true,bne_iff_ne] at h
    have hl := (Nat.log2_lt h.1).mpr hx
    let u := (⟨x.log2,hl⟩ : Fin n)
    have sm (b : ℕ) (i : Fin n) : i ∈ support n b ↔ b.testBit i.val := by simp [support]
    have hm : u ∈ support n x := (sm _ _).mpr (Nat.testBit_log2 h.1)
    have he : support n (x % 2^x.log2) = (support n x).erase u := by
      ext i
      rw [sm,Nat.testBit_mod_two_pow, Bool.and_eq_true,decide_eq_true_eq,
        Finset.mem_erase,sm,Ne,Fin.ext_iff]
      by_cases hi : x.testBit i.val = true
      · have hle : i.val ≤ x.log2 := (Nat.le_log2 h.1).mpr (by
          by_contra! e
          rw [Nat.testBit_lt_two_pow e] at hi
          contradiction)
        simp only [hi,and_true,u]
        omega
      · simp [hi]
    have hh := ih h.2 ((Nat.mod_lt _ (pow_pos (by decide) _)).trans_le
      (Nat.pow_le_pow_right (by decide) hl.le))
    rw [he,Finset.card_erase_of_mem hm] at hh
    have := Finset.card_pos.mpr ⟨_,hm⟩
    omega

lemma bitCheck_sound (h : bitCheck a n x = true) (hn : a ≤ n) :
    x < 2^n ∧ (support n x).card = a := by
  simp only [bitCheck,Bool.and_eq_true,decide_eq_true_eq] at h
  refine ⟨h.1,?_⟩
  split at h
  · exact bits_card h.2 h.1
  · have hh := bits_card h.2
      (Nat.xor_lt_two_pow (Nat.sub_lt (by positivity) (by decide)) h.1)
    rw [full,Binary.complement_support,Finset.card_compl,Fintype.card_fin] at hh
    have hl : (support n x).card ≤ n := by simpa using (support n x).card_le_univ
    omega

lemma increasing_sound {g : List ℕ} (h : increasing g = true) : g.Pairwise (· < ·) := by
  induction g with
  | nil => simp
  | cons x xs ih =>
    match xs with
    | [] => simp
    | y :: ys =>
      rw [increasing,Bool.and_eq_true,decide_eq_true_eq] at h
      have hi := ih h.2
      refine List.pairwise_cons.mpr ⟨fun z hz => ?_,hi⟩
      rcases List.mem_cons.mp hz with rfl|hz
      · exact h.1
      · exact h.1.trans ((List.pairwise_cons.mp hi).1 _ hz)

theorem valid_sound {u : Node} (h : u.valid = true) : u.Valid := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  refine ⟨h.1.1,h.1.2,?_⟩
  rintro ⟨g,k⟩ hk
  have hh := h.2 _ hk
  exact ⟨fun x hx => bitCheck_sound (hh.2 x hx) h.1.2.le,
    (increasing_sound hh.1).imp (fun hl => ne_of_lt hl)⟩

#print axioms valid_sound
end TR31.Node
