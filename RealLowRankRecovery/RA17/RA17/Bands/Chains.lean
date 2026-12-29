import RA17.Bands.Defs
import RA17.Bands.AP

/-!
# A bound from ordered chains of occupied positions

Represent each rank-two factor by the projective direction of a row or
column. A position is occupied exactly when these directions differ.
Two chains bound the number of rows, columns and directions. In the
equality case one chain extends to a full rectangle, so equality forces
arithmetic progression structure in the sums.
-/

namespace RA17.Bands
open Finset
open scoped Classical

variable {d : ℕ}

/-- The first row and last column in this rectangle are occupied.
Their sums overlap at most at the shared corner. -/
private lemma chain_count (I J : Finset (Fin (d+1))) (T : Finset ℕ)
    (i j : Fin (d+1))
    (hi : ∀ x ∈ I, i ≤ x) (hj : ∀ y ∈ J, y ≤ j)
    (hI : ∀ x ∈ I, x.val + j.val ∈ T)
    (hJ : ∀ y ∈ J, i.val + y.val ∈ T) :
    I.card + J.card ≤ T.card + 1 := by
  let A := I.image (fun x => x.val + j.val)
  let B := J.image (fun y => i.val + y.val)
  have ha : A.card = I.card :=
    card_image_of_injective _ (fun _ _ hh => Fin.ext (Nat.add_right_cancel hh))
  have hb : B.card = J.card :=
    card_image_of_injective _ (fun _ _ hh => Fin.ext (Nat.add_left_cancel hh))
  have ht : A ∪ B ⊆ T := by
    intro z hz
    rcases mem_union.mp hz with hz|hz
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      exact hI x hx
    · obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
      exact hJ y hy
  have hu : A ∩ B ⊆ {i.val+j.val} := by
    intro z hz
    obtain ⟨hx,hy⟩ := mem_inter.mp hz
    obtain ⟨x,hxi,rfl⟩ := mem_image.mp hx
    obtain ⟨y,hy,he⟩ := mem_image.mp hy
    have hi' := Fin.le_def.mp (hi x hxi)
    have hj' := Fin.le_def.mp (hj y hy)
    apply mem_singleton.mpr
    omega
  have he := card_union_add_card_inter A B
  rw [ha,hb] at he
  have hp := card_le_card hu
  rw [card_singleton] at hp
  exact he ▸ Nat.add_le_add (card_le_card ht) hp

private noncomputable def omitLabel (I : Finset (Fin (d+1))) (a : Fin (d+1) → ℂ)
    (x : ℂ) : Finset (Fin (d+1)) := I.filter fun i => a i ≠ x

private lemma mem_omitLabel {I : Finset (Fin (d+1))} {a : Fin (d+1) → ℂ}
    {x : ℂ} {i : Fin (d+1)} : i ∈ omitLabel I a x ↔ i ∈ I ∧ a i ≠ x :=
  mem_filter

private lemma omitLabel_nonempty {I : Finset (Fin (d+1))} {a : Fin (d+1) → ℂ}
    (hI : 2 ≤ (I.image a).card) (x : ℂ) : (omitLabel I a x).Nonempty := by
  obtain ⟨u,hu,v,hv,hne⟩ := one_lt_card.mp hI
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
  by_cases hx : a i = x
  · exact ⟨j,mem_omitLabel.mpr ⟨hj,hx ▸ Ne.symm hne⟩⟩
  · exact ⟨i,mem_omitLabel.mpr ⟨hi,hx⟩⟩

/-- Two chains start at the same minimum label, using the last
occurrence of a different label on each axis as the turning point. -/
private lemma one_chain (I J : Finset (Fin (d+1))) (a b : Fin (d+1) → ℂ)
    (T : Finset ℕ)
    (h : ∀ i ∈ I, ∀ j ∈ J, a i ≠ b j → i.val+j.val ∈ T)
    (u : I.Nonempty) (α : ℂ) (ha : a (I.min' u) = α)
    (v : (omitLabel J b α).Nonempty) :
    (omitLabel I a (b ((omitLabel J b α).max' v))).card + (omitLabel J b α).card ≤
      T.card + 1 := by
  refine chain_count _ _ _ (I.min' u) ((omitLabel J b α).max' v) ?_ ?_ ?_ ?_
  · intro x hx
    exact min'_le _ _ (mem_omitLabel.mp hx).1
  · intro y hy
    exact le_max' _ _ hy
  · intro x hx
    exact h _ (mem_omitLabel.mp hx).1 _ (mem_omitLabel.mp (max'_mem _ v)).1
      (mem_omitLabel.mp hx).2
  · intro y hy
    apply h _ (min'_mem _ u) _ (mem_omitLabel.mp hy).1
    rw [ha]
    exact (mem_omitLabel.mp hy).2.symm

private lemma count_remainder (I : Finset (Fin (d+1))) (a : Fin (d+1) → ℂ)
    {x y : ℂ} (hne : y ≠ x) :
    (omitLabel I a x).card + (omitLabel I a y).card =
    I.card + (omitLabel I a x ∩ omitLabel I a y).card := by
  have hu : omitLabel I a x ∪ omitLabel I a y = I := by
    ext i
    simp only [mem_union, mem_omitLabel]
    grind
  rw [← card_union_add_card_inter,hu]

private lemma label_estimate (I J : Finset (Fin (d+1))) (a b : Fin (d+1) → ℂ)
    {α γ δ : ℂ} (hg : γ ∈ I.image a) (hd : δ ∈ J.image b)
    (hg' : γ ≠ α) (hd' : δ ≠ α) :
    let X := omitLabel I a α ∩ omitLabel I a δ
    let Y := omitLabel J b α ∩ omitLabel J b γ
    let k := (I.image a ∪ J.image b).card
    k ≤ X.card + Y.card + 2 ∧
      (k = X.card + Y.card + 2 →
        ∀ i ∈ omitLabel I a δ, ∀ j ∈ omitLabel J b α, a i ≠ b j) := by
  intro X Y k
  let L := X.image a ∪ Y.image b
  have hleft (i) (hi : i ∈ I) (ha : a i ≠ α) (hd : a i ≠ δ) : a i ∈ X.image a :=
    mem_image_of_mem _ (mem_inter.mpr
      ⟨mem_omitLabel.mpr ⟨hi,ha⟩,mem_omitLabel.mpr ⟨hi,hd⟩⟩)
  have hright (j) (hj : j ∈ J) (ha : b j ≠ α) (hc : b j ≠ γ) : b j ∈ Y.image b :=
    mem_image_of_mem _ (mem_inter.mpr
      ⟨mem_omitLabel.mpr ⟨hj,ha⟩,mem_omitLabel.mpr ⟨hj,hc⟩⟩)
  have hgmem (hne : γ ≠ δ) : γ ∈ L := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hg
    exact mem_union.mpr (.inl (hleft _ hi hg' hne))
  have subset : I.image a ∪ J.image b ⊆ insert α (insert δ L) := by
    intro z hz
    rw [mem_insert,mem_insert]
    by_cases h : z = α
    · exact .inl h
    right
    by_cases h' : z = δ
    · exact .inl h'
    right
    rcases mem_union.mp hz with hz|hz
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
      exact mem_union.mpr (.inl (hleft _ hi h h'))
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
      by_cases he : b j = γ
      · rw [he]
        exact hgmem (he ▸ h')
      exact mem_union.mpr (.inr (hright _ hj h he))
  have hk : k ≤ (insert δ L).card + 1 :=
    (card_le_card subset).trans (card_insert_le _ _)
  have hk' := card_insert_le δ L
  have hu : L.card ≤ (X.image a).card + (Y.image b).card := card_union_le _ _
  have hu' : (X.image a).card + (Y.image b).card ≤ X.card + Y.card :=
    Nat.add_le_add card_image_le card_image_le
  refine ⟨by omega,?_⟩
  intro he
  have hgd : γ = δ := by
    by_contra hne
    have hdmem : δ ∈ L := by
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hd
      exact mem_union.mpr (.inr (hright _ hj hd' (Ne.symm hne)))
    rw [insert_eq_of_mem hdmem] at hk
    omega
  have hdj : Disjoint (X.image a) (Y.image b) := by
    apply card_union_eq_card_add_card.mp
    change L.card = _
    omega
  intro i hi j hj hij
  obtain ⟨hi,hi'⟩ := mem_omitLabel.mp hi
  obtain ⟨hj,hj'⟩ := mem_omitLabel.mp hj
  have h1 := hleft i hi (hij ▸ hj') hi'
  have h2 := hright j hj hj' (by rw [← hij,hgd]; exact hi')
  exact disjoint_left.mp hdj h1 (hij ▸ h2)

private lemma initial_label (I J : Finset (Fin (d+1))) (a b : Fin (d+1) → ℂ) (T : Finset ℕ)
    (u : I.Nonempty) (v : J.Nonempty)
    (h : ∀ i ∈ I, ∀ j ∈ J, a i ≠ b j → i.val+j.val ∈ T)
    (hmax : ∀ z ∈ T, ∃ i ∈ I, ∃ j ∈ J, ∃ x ∈ I, ∃ y ∈ J,
      a i ≠ b j ∧ a x ≠ b y ∧ i.val+j.val=z ∧ x.val+y.val=z ∧ i ≠ x) :
    a (I.min' u) = b (J.min' v) := by
  by_contra hne
  obtain ⟨i,hi,j,hj,x,hx,y,hy,_,_,hij,hxy,hix⟩ := hmax _
    (h _ (min'_mem _ u) _ (min'_mem _ v) hne)
  have h1 := Fin.le_def.mp (min'_le _ _ hi)
  have h2 := Fin.le_def.mp (min'_le _ _ hj)
  have h3 := Fin.le_def.mp (min'_le _ _ hx)
  have h4 := Fin.le_def.mp (min'_le _ _ hy)
  exact hix (Fin.ext (by omega))

/-- Equality forces the existence of an occupied rectangle
with equality in the ordinary sumset bound. -/
theorem chains_rectangle (I J : Finset (Fin (d+1))) (a b : Fin (d+1) → ℂ) (T : Finset ℕ)
    (hI : 2 ≤ (I.image a).card) (hJ : 2 ≤ (J.image b).card)
    (hT : ∀ z, z ∈ T ↔ ∃ i ∈ I, ∃ j ∈ J, a i ≠ b j ∧ i.val + j.val = z)
    (hmax : ∀ z ∈ T, ∃ i ∈ I, ∃ j ∈ J, ∃ x ∈ I, ∃ y ∈ J,
      a i ≠ b j ∧ a x ≠ b y ∧ i.val+j.val=z ∧ x.val+y.val=z ∧ i ≠ x) :
    let n := I.card + J.card + (I.image a ∪ J.image b).card
    n ≤ 2*T.card + 4 ∧ (n = 2*T.card + 4 →
      ∃ X Y : Finset (Fin (d+1)), X.Nonempty ∧ Y.Nonempty ∧
        (∀ i ∈ X, ∀ j ∈ Y, i.val+j.val ∈ T) ∧ X.card + Y.card = T.card + 1) := by
  intro n
  have h (i) (hi : i ∈ I) (j) (hj : j ∈ J) (hij : a i ≠ b j) : i.val+j.val ∈ T :=
    (hT _).mpr ⟨i,hi,j,hj,hij,rfl⟩
  have h' (j) (hj : j ∈ J) (i) (hi : i ∈ I) (hij : b j ≠ a i) : j.val+i.val ∈ T := by
    rw [Nat.add_comm]
    exact h _ hi _ hj hij.symm
  have u : I.Nonempty := card_pos.mp (lt_of_lt_of_le (by omega : 0 < 2) (hI.trans card_image_le))
  have v : J.Nonempty := card_pos.mp (lt_of_lt_of_le (by omega : 0 < 2) (hJ.trans card_image_le))
  let α := a (I.min' u)
  have ha : b (J.min' v) = α := (initial_label I J a b T u v h hmax).symm
  have hA := omitLabel_nonempty hI α
  have hB := omitLabel_nonempty hJ α
  let γ := a ((omitLabel I a α).max' hA)
  let δ := b ((omitLabel J b α).max' hB)
  have hγ := mem_omitLabel.mp (max'_mem _ hA)
  have hδ := mem_omitLabel.mp (max'_mem _ hB)
  have h1 : (omitLabel I a δ).card + (omitLabel J b α).card ≤ T.card + 1 :=
    one_chain I J a b T h u α rfl hB
  have h2 : (omitLabel J b γ).card + (omitLabel I a α).card ≤ T.card + 1 :=
    one_chain J I b a T h' v α ha hA
  have h3 := count_remainder I a (x := α) (y := δ) hδ.2
  have h4 := count_remainder J b (x := α) (y := γ) hγ.2
  obtain ⟨h5,h6⟩ := label_estimate I J a b (α := α) (γ := γ) (δ := δ)
    (mem_image_of_mem _ hγ.1) (mem_image_of_mem _ hδ.1) hγ.2 hδ.2
  unfold n
  refine ⟨by omega,fun he => ?_⟩
  refine ⟨omitLabel I a δ, omitLabel J b α,omitLabel_nonempty hI δ,hB,?_,by omega⟩
  intro i hi j hj
  have hne := h6 (by omega) _ hi _ hj
  exact h _ (mem_omitLabel.mp hi).1 _ (mem_omitLabel.mp hj).1 hne

/-- The signed-band bound, with strictness when the central band is absent.
Here indices run from 0 to d. A signed offset s is represented by d+s. -/
theorem chains {d p : ℕ} (hd : d < 2*p) (hp : ∃ k : ℕ, p = 2^k)
    (I J : Finset (Fin (d+1))) (a b : Fin (d+1) → ℂ) (T : Finset ℕ)
    (hI : 2 ≤ (I.image a).card) (hJ : 2 ≤ (J.image b).card)
    (hT : ∀ z, z ∈ T ↔ ∃ i ∈ I, ∃ j ∈ J, a i ≠ b j ∧ i.val + j.val = z)
    (hmax : ∀ z ∈ T, ∃ i ∈ I, ∃ j ∈ J, ∃ x ∈ I, ∃ y ∈ J,
      a i ≠ b j ∧ a x ≠ b y ∧ i.val+j.val=z ∧ x.val+y.val=z ∧ i ≠ x)
    (h1 : d+p ∈ T) (h2 : d-p ∈ T) (hp' : p ≤ d) :
    I.card + J.card + (I.image a ∪ J.image b).card ≤ 2*T.card + 4 ∧
      (d ∉ T → I.card + J.card + (I.image a ∪ J.image b).card < 2*T.card + 4) := by
  obtain ⟨hw,hr⟩ := chains_rectangle I J a b T hI hJ hT hmax
  refine ⟨hw, fun hn => lt_of_le_of_ne hw (fun he => ?_)⟩
  obtain ⟨X,Y,hX,hY,hgood,heq⟩ := hr he
  exact hn (ap hd hp X Y T hX hY hgood h1 h2 hp' heq)

#print axioms chains_rectangle
#print axioms chains

end RA17.Bands
