module
public import TR31.NodeValid
public import TR31.NodeAxis

/-! # Identifying coordinate lines, stars and faces after an axis cut -/
@[expose] public section
noncomputable section
namespace TR31.Node
open Orbit
open Binary (masks support)
variable {p n : ℕ} {g : List ℕ}

lemma contains_core {I : Finset (Fin n)} (hv : Binary.Valid p n g) (hd : g.Nodup)
    (hI : I.card+1=p) (hc : ∀ x ∈ g, I ⊆ support n x)
    (hl : g.length = n-I.card) : Binary.Extends g I := by
  let f (i : Fin n) := insert i I
  have hs : g.toFinset.image (support n) ⊆ Iᶜ.image f := by
    intro J hJ
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hJ
    have hx' := List.mem_toFinset.mp hx
    have he := (hv x hx').2
    obtain ⟨i,hi,hi'⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show I.card < (support n x).card by omega)
    refine Finset.mem_image.mpr ⟨i,Finset.mem_compl.mpr hi',
      Finset.eq_of_subset_of_card_le (Finset.insert_subset hi (hc _ hx')) ?_⟩
    rw [Finset.card_insert_of_notMem hi',he,hI]
  have he : g.toFinset.image (support n) = Iᶜ.image f := by
    apply Finset.eq_of_subset_of_card_le hs
    apply Finset.card_image_le.trans
    rw [Finset.card_image_of_injOn,Finset.card_compl,Fintype.card_fin,
      List.toFinset_card_of_nodup hd,hl]
    intro x hx y hy
    exact Binary.support_inj (hv x (List.mem_toFinset.mp hx)).1
      (hv y (List.mem_toFinset.mp hy)).1
  intro i hi
  have ha : f i ∈ g.toFinset.image (support n) :=
    he.symm ▸ Finset.mem_image_of_mem f (Finset.mem_compl.mpr hi)
  obtain ⟨x,hx,hx'⟩ := Finset.mem_image.mp ha
  exact ⟨x,List.mem_toFinset.mp hx,hx'⟩

lemma support_test (i : Fin n) (x : ℕ) : i ∈ support n x ↔ x.testBit i := by simp [support]

lemma common_le {x : ℕ} (hx : x ∈ g) : support n (common n g) ⊆ support n x := by
  induction g with
  | nil => contradiction
  | cons a l ih =>
    intro i hi
    have he : i ∈ support n a ∧ i ∈ support n (common n l) := by
      simpa [support_test,common,Nat.testBit_and] using hi
    rcases List.mem_cons.mp hx with rfl|hx
    · exact he.1
    · exact ih hx he.2

lemma le_combined {x : ℕ} (hx : x ∈ g) : support n x ⊆ support n (combined g) := by
  induction g with
  | nil => contradiction
  | cons a l ih =>
    intro i hi
    have he : i ∈ support n a ∨ i ∈ support n (combined l) := by
      rcases List.mem_cons.mp hx with rfl|hx
      · exact .inl hi
      · exact .inr (ih hx hi)
    simpa [support_test,combined,Nat.testBit_or] using he

lemma classify_star (hp : 0<p) (hn : p<n) (hv : Binary.Valid p n g) (hd : g.Nodup)
    (hl : g.length = n-p+1) (hc : bitCheck (p-1) n (common n g) = true) :
    Same (masks p n (stars p n)) (masks p n g) := by
  have hb := (bitCheck_sound hc (by omega)).2
  obtain _|k := p
  · omega
  have he := contains_core hv hd (I:=support n (common n g)) (by omega)
    (fun _ hx => common_le hx) (by omega)
  obtain ⟨u,hu,he⟩ := he.geometry (p:=k) (by omega) (by omega)
  rw [he]
  exact as_stars hu hn

lemma classify_face (hp : 0<p) (hn : p<n) (hv : Binary.Valid p n g) (hd : g.Nodup)
    (hl : g.length = p+1) (hc : bitCheck (p+1) n (combined g) = true) :
    Same (masks p n (faces p n)) (masks p n g) := by
  have hb := (bitCheck_sound hc (by omega)).2
  let I := (support n (combined g))ᶜ
  have hI : I.card = n-(p+1) := by rw [show I = _ from rfl,Finset.card_compl,Fintype.card_fin,hb]
  have hd' : (Binary.complement n g).Nodup := hd.map (by
    intro x y hxy
    change (2^n-1) ^^^ x = (2^n-1) ^^^ y at hxy
    have hh := congrArg (fun x => (2^n-1) ^^^ x) hxy
    simpa [← Nat.xor_assoc] using hh)
  have he := contains_core (Binary.valid_complement hv) hd' (I:=I) (by omega)
    (by
      intro x hx
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
      rw [Binary.complement_support]
      exact Finset.compl_subset_compl.mpr (le_combined hy))
    (by simp [Binary.complement]; omega)
  obtain ⟨u,hu,he⟩ := he.face_geometry (p:=p) (by simpa [I] using hb)
    (by simp [Binary.complement,hl])
  rw [Binary.complement_complement] at he
  rw [he]
  exact as_faces hu hp hn

lemma merge_perm (g : List ℕ) (k : ℕ) (rs : Runs) :
    (expand (merge g k rs)).Perm (List.replicate k g ++ expand rs) := by
  induction rs with
  | nil => simp [merge,expand]
  | cons q rs ih =>
    obtain ⟨h,m⟩ := q
    rw [merge]
    split
    · subst h; simp only [expand,List.flatMap_cons,List.replicate_add,List.append_assoc]; exact .refl _
    · split
      · rfl
      · change (List.replicate m h ++ expand (merge g k rs)).Perm
          (List.replicate k g ++ (List.replicate m h ++ expand rs))
        apply (ih.append_left _).trans
        rw [← List.append_assoc,← List.append_assoc]
        exact List.perm_append_comm.append_right _

def Layer.toSpaces (p n : ℕ) (l : Layer) :=
  List.replicate l.s (masks p n (stars p n)) ++
  List.replicate l.b (masks p n (faces p n)) ++
  List.replicate l.f (masks p n [full p]) ++ rest p n l.other

lemma classify_preserves (hp : 0<p) (hn : p<n) (hv : Binary.Valid p n g) (hd : g.Nodup)
    (k : ℕ) (l : Layer) :
    Preserves ((classify p n g k l).toSpaces p n)
      (List.replicate k (masks p n g) ++ l.toSpaces p n) := by
  classical
  rw [classify]
  split
  · simpa only [List.nil_append] using
      (Preserves.nil (List.replicate k (masks p n g))).append (Preserves.refl (l.toSpaces p n))
  split
  · rename_i hl
    obtain ⟨u,hu,he⟩ := Binary.one_geometry hv hl
    rw [he]
    apply Preserves.trans _ (((as_point hu hn.le).run k).append (Preserves.refl (l.toSpaces p n)))
    apply Preserves.perm
    rw [List.perm_iff_count]
    intro a
    simp only [Layer.toSpaces,List.replicate_add,List.count_append]
    omega
  split
  · rename_i hc
    apply Preserves.trans _
      (((classify_star hp hn hv hd hc.1 hc.2).run k).append (Preserves.refl (l.toSpaces p n)))
    apply Preserves.perm
    rw [List.perm_iff_count]
    intro a
    simp only [Layer.toSpaces,List.replicate_add,List.count_append]
    omega
  split
  · rename_i hc
    apply Preserves.trans _
      (((classify_face hp hn hv hd hc.1 hc.2).run k).append (Preserves.refl (l.toSpaces p n)))
    apply Preserves.perm
    rw [List.perm_iff_count]
    intro a
    simp only [Layer.toSpaces,List.replicate_add,List.count_append]
    omega
  · apply Preserves.perm
    have hi := (merge_perm g k l.other).map (masks p n)
    rw [List.map_append,List.map_replicate] at hi
    apply (hi.append_left _).trans
    rw [List.perm_iff_count]
    intro a
    simp only [Layer.toSpaces,rest,List.count_append]
    omega

lemma canonical_preserves (hp : 0<p) (hn : p<n) (rs : Runs) (hv : RunValid p n rs) :
    Preserves ((canonical p n rs).toSpaces p n) (rest p n rs) := by
  induction rs with
  | nil => exact Preserves.refl _
  | cons q rs ih =>
    obtain ⟨g,k⟩ := q
    obtain ⟨hg,hd⟩ := hv (g,k) List.mem_cons_self
    rw [canonical,List.foldr_cons]
    apply (classify_preserves hp hn hg hd k _).trans
    change Preserves _ ((List.replicate k g ++ expand rs).map (masks p n))
    rw [List.map_append,List.map_replicate]
    exact (Preserves.refl _).append (ih (fun y hy => hv y (by simp [hy])))

#print axioms canonical_preserves
end TR31.Node
