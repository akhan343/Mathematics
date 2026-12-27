module
public import RA18.SplitTransfer
@[expose] public section
/-! Leaf elimination in a compatible system of splits. The size-equality
case of the separation count identifies the next pivot. -/
open Matrix Finset
open scoped Classical
noncomputable section
namespace RA18.Cuts
open Contact Complete
variable {r : ℕ}
local notation "V" => (Fin r → ℝ)
variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : Frame ι r} {S : Finset ι} {w : ι → ℝ}
variable {B C : Frame (↥S) r} {b : ↥S → ℝ}
def Separates (A : Frame ι r) (B : Frame (↥S) r) (U : Finset (↥S)) (Y : Finset ι) :=
  ∀ i ∈ U, ∀ j ∈ U, i ≠ j → ∃ a ∈ Y, coord B (A a) i ≠ coord B (A a) j

variable {U : Finset (↥S)} {Y : Finset ι}

lemma constant_off {α : Type} [Fintype α] (i : α)
    {L : Frame α r} (H : Simple L) {y : Fin r → ℝ}
    (h : Inserts L y) {j k : α} (hj : j ∈ part i (coord L y)) (hk : k ∈ part i (coord L y)) :
    coord L y j = coord L y k :=
  (H.two h k i j (mem_filter.mp hk).2).resolve_right (mem_filter.mp hj).2

omit [Fintype ι] in
lemma Base.terminal (D : Base A S B C b) (H : Compatible A B) (hY : Y.Nonempty) :
    ∃ a ∈ Y, ∃ root : ↥S, let T := part root (coord B (A a))
      ∀ p ∈ Y, ∀ i ∈ T, ∀ j ∈ T, coord B (A p) i = coord B (A p) j := by
  obtain ⟨root⟩ : Nonempty ↥S := Fintype.card_pos_iff.mp (by rw [D.simple.size];omega)
  let f := fun a => part root (coord B (A a))
  obtain ⟨a,ha,hmin⟩ := exists_min_image Y (fun p => (f p).card) hY
  refine ⟨a,ha,root,?_⟩
  intro T p hp i hi j hj
  change i ∈ f a at hi
  change j ∈ f a at hj
  have hmain : f a ⊆ f p ∨ f p ⊆ f a ∨ Disjoint (f a) (f p) :=
    laminar D H root Y (f a) (mem_image_of_mem f ha) (f p) (mem_image_of_mem f hp)
  rcases hmain with h|h|h
  · exact constant_off root D.simple (D.ins p) (h hi) (h hj)
  · have he := eq_of_subset_of_card_le h (hmin p hp)
    rw [← he] at hi hj
    exact constant_off root D.simple (D.ins p) hi hj
  have h0 (k) (hk : k ∈ f a) : coord B (A p) k = coord B (A p) root := by
    by_contra e
    exact disjoint_left.mp h hk (mem_filter.mpr ⟨mem_univ _,e⟩)
  exact (h0 i hi).trans (h0 j hj).symm

omit [Fintype ι] in
lemma Separates.separation (_D : Base A S B C b) (h : Separates A B U Y)
    {a : ι} (root : ↥S) :
    Separates A B (U \ part root (coord B (A a))) (Y.erase a) := by
  intro i hi j hj hn
  obtain ⟨p,hp,hne⟩ := h _ (mem_sdiff.mp hi).1 _ (mem_sdiff.mp hj).1 hn
  refine ⟨p,mem_erase.mpr ⟨?_,hp⟩,hne⟩
  rintro rfl
  simp [part] at hi hj
  exact hne (hi.2.trans hj.2.symm)

omit [Fintype ι] in
lemma Base.sep_count (D : Base A S B C b) (H : Compatible A B)
    (h : Separates A B U Y) : U.card ≤ Y.card + 1 := by
  induction Y using Finset.strongInductionOn generalizing U with
  | _ Y ih =>
    by_cases hy : Y.Nonempty
    · obtain ⟨a,ha,root,h0⟩ := D.terminal H hy
      let T := part root (coord B (A a))
      have hl : (U ∩ T).card ≤ 1 := by
        rw [card_le_one]
        intro i hi j hj
        by_contra e
        obtain ⟨p,hp,hp'⟩ := h i (mem_inter.mp hi).1 j (mem_inter.mp hj).1 e
        exact hp' (h0 p hp i (mem_inter.mp hi).2 j (mem_inter.mp hj).2)
      have hk := ih _ (erase_ssubset ha) (h.separation D root)
      change (U \ T).card ≤ (Y.erase a).card+1 at hk
      rw [card_erase_of_mem ha] at hk
      have he := card_sdiff_add_card_inter U T
      have hh := card_pos.mpr hy
      omega
    have he := not_nonempty_iff_eq_empty.mp hy
    rw [he,card_empty,zero_add,card_le_one]
    intro i hi j hj
    by_contra e
    obtain ⟨p,hp,_⟩ := h i hi j hj e
    exact hy ⟨p,hp⟩

omit [Fintype ι] in
theorem Base.peel (D : Base A S B C b) (H : Compatible A B) (h : Separates A B U Y)
    (hs : U.card = Y.card+1) (hy : Y.Nonempty) :
    ∃ a ∈ Y, ∃ i ∈ U, Separates A B (U.erase i) (Y.erase a) ∧
      (∀ j ∈ U.erase i, coord B (A a) i ≠ coord B (A a) j) ∧
      ∀ p ∈ Y.erase a, ∀ j, coord B (A a) j = coord B (A a) i →
          coord B (A p) j = coord B (A p) i := by
  obtain ⟨a,ha,root,h0⟩ := D.terminal H hy
  let T := part root (coord B (A a))
  have hh : (U ∩ T).Nonempty := by
    have hl := D.sep_count H (h.separation (a:=a) D root)
    rw [card_erase_of_mem ha] at hl
    have hk := card_sdiff_add_card_inter U T
    have hp := card_pos.mpr hy
    change (U \ T).card ≤ Y.card - 1 + 1 at hl
    exact card_pos.mp (by omega)
  obtain ⟨i,hi⟩ := hh
  have hu := (mem_inter.mp hi).1
  have ht := (mem_inter.mp hi).2
  have hout (j) (hj : j ∈ U.erase i) : j ∉ T := by
    intro he
    obtain ⟨p,hp,hne⟩ := h j (mem_erase.mp hj).2 i hu (mem_erase.mp hj).1
    exact hne (h0 p hp j he i ht)
  refine ⟨a,ha,i,hu,?_,?_,?_⟩
  · intro j hj k hk hne
    exact h.separation D root j (mem_sdiff.mpr ⟨(mem_erase.mp hj).2,hout j hj⟩)
      k (mem_sdiff.mpr ⟨(mem_erase.mp hk).2,hout k hk⟩) hne
  · intro j hj eq
    apply hout j hj
    exact mem_filter.mpr ⟨mem_univ _,eq ▸ (mem_filter.mp ht).2⟩
  intro p hp j hh
  apply h0 p (mem_erase.mp hp).2 j _ i ht
  exact mem_filter.mpr ⟨mem_univ _,hh.symm ▸ (mem_filter.mp ht).2⟩

end RA18.Cuts
