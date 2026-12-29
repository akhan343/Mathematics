module
public import TR31.OpeningPair
public import TR31.OrbitFirst

/-!
# Joining the pair transfer to two lists of ordinary spaces

The third group of the two lists consists of arbitrary subspaces
contained in the projection and kernel of the pair. Partial groups
may be included in full ones at either end independently.
-/

@[expose] public section
noncomputable section
namespace TR31.Opening
open Orbit Module
open Transfer (V inside front inc e forget)
variable {p n s A B C r t u : ℕ}

theorem ungroup (x y w z : Fin p → V n) (hs : A+B+2*C=s)
    (hg : Good (three A B C (wedgeTangent ℂ x) (wedgeTangent ℂ y)
      (wedgeTangent ℂ w ⊔ wedgeTangent ℂ z)) r) :
    r ≤ secRank p n s := by
  obtain ⟨g,hg⟩ := hg
  let I := Fin A ⊕ Fin B ⊕ Fin C ⊕ Fin C
  let U : I → Fin p → V n := Sum.elim (fun i => (g (.inl i)) ∘ x)
    (Sum.elim (fun j => (g (.inr (.inl j))) ∘ y)
      (Sum.elim (fun k => (g (.inr (.inr k))) ∘ w)
        (fun k => (g (.inr (.inr k))) ∘ z)))
  have hc : Fintype.card I = s := by simp [I]; omega
  refine hg.trans ((Submodule.finrank_mono ?_).trans (tangent_to_secRank hc U))
  apply iSup_le
  rintro (i|j|k)
  · rw [three,Sum.elim_inl,Transfer.move_tangent]
    exact le_iSup_of_le (.inl i) le_rfl
  · rw [three,Sum.elim_inr,Sum.elim_inl,Transfer.move_tangent]
    exact le_iSup_of_le (.inr (.inl j)) le_rfl
  · rw [three,Sum.elim_inr,Sum.elim_inr,move_sup,Transfer.move_tangent,Transfer.move_tangent]
    exact sup_le (le_iSup_of_le (.inr (.inr (.inl k))) le_rfl)
      (le_iSup_of_le (.inr (.inr (.inr k))) le_rfl)

theorem join {l m : ℕ} (x : Fin (p+1) → V n) (y : Fin p → V n)
    (w z : Fin (p+1) → V (n+1))
    (hx : Good (three A B C (wedgeTangent ℂ x) (Transfer.star y)
      ((wedgeTangent ℂ w ⊔ wedgeTangent ℂ z).map (forget (p+1) n))) l)
    (hy : Good (three B A C (wedgeTangent ℂ y) (Transfer.faces x)
      ((wedgeTangent ℂ w ⊔ wedgeTangent ℂ z).comap (front p n))) m)
    (hs : A+B+2*C=s) : l+m ≤ secRank (p+1) (n+1) s := by
  apply ungroup (inc n ∘ x) (Fin.cons (e n) (inc n ∘ y)) w z hs
  apply cut _ _ hx hy.swap
  · rintro (i|j|k)
    · exact Transfer.projected_of_inside (Transfer.map_tangent x)
    · exact Transfer.projected_of_inside (le_sup_left.trans (Transfer.tangent_through y))
    · exact le_rfl
  · rintro (i|j|k)
    · exact le_sup_right.trans (Transfer.tangent_avoids x)
    · exact Transfer.front_tangent y
    · rintro _ ⟨x,hx,rfl⟩
      exact hx

theorem enlarge {α β : Type} {S : α → Space p n} {T : β → Space p n}
    (hs : Good S r) (f : α → β) (hf : Function.Injective f)
    (he : ∀ i, ∃ g, S i ≤ move g (T (f i))) : Good T r := by
  classical
  choose A hA using he
  obtain ⟨g,hg⟩ := hs
  let G : β → Auto n := Function.extend f (fun i => (A i).trans (g i))
    (fun _ => LinearEquiv.refl ℂ _)
  refine ⟨G,hg.trans (Submodule.finrank_mono (iSup_le ?_))⟩
  intro i
  apply le_iSup_of_le (f i)
  have h : G (f i) = (A i).trans (g i) := hf.extend_apply _ _ _
  rw [h,← move_trans]
  exact Submodule.map_mono (hA i)

def family {α : Type} (t u : ℕ) (X Y : Space p n) (Z : α → Space p n) :
    Fin t ⊕ Fin u ⊕ α → Space p n := Sum.elim (fun _ => X) (Sum.elim (fun _ => Y) Z)

theorem included {X Y Z U W : Space p n} {J : Fin u → Space p n}
    (hx : ∃ g, U ≤ move g X) (hy : ∃ g, W ≤ move g Y)
    (ht : t ≤ A) (h : (u ≤ C ∧ ∀ i, J i ≤ Z) ∨ (t+u ≤ A ∧ ∀ i, J i ≤ X))
    (hg : Good (family t B U W J) r) : Good (three A B C X Y Z) r := by
  rcases h with ⟨hu,h⟩|⟨hu,h⟩
  · let f : Fin t ⊕ Fin B ⊕ Fin u → Fin A ⊕ Fin B ⊕ Fin C :=
      Sum.map (Fin.castLE ht) (Sum.map id (Fin.castLE hu))
    apply enlarge hg f
    · exact (Fin.castLE_injective _).sumMap (Function.injective_id.sumMap (Fin.castLE_injective _))
    rintro (i|i|i)
    · exact hx
    · exact hy
    · exact ⟨LinearEquiv.refl ℂ _,by rw [move_one]; exact h i⟩
  · let f : Fin t ⊕ Fin B ⊕ Fin u → Fin A ⊕ Fin B ⊕ Fin C := Sum.elim
      (fun i => .inl (Fin.castLE ht i))
      (Sum.elim (fun i => .inr (.inl i))
        (fun i => .inl ⟨t+i.val,by omega⟩))
    apply enlarge hg f
    · rintro (i|i|i) (j|j|j) <;> simp [f,Fin.ext_iff] <;> omega
    rintro (i|i|i)
    · exact hx
    · exact hy
    · exact ⟨LinearEquiv.refl ℂ _,by rw [move_one]; exact h i⟩


private theorem block_index (t B : ℕ) (x y : List ℕ) (l : List (List ℕ)) :
    ∃ f : Fin t ⊕ Fin B ⊕ Fin l.length →
        Fin (List.replicate t x ++ List.replicate B y ++ l).length,
      Function.Surjective f ∧
      ∀ i, (List.replicate t x ++ List.replicate B y ++ l).get (f i) =
        Sum.elim (fun _ => x) (Sum.elim (fun _ => y) l.get) i := by
  let L := List.replicate t x ++ List.replicate B y ++ l
  have hl : L.length = t + B + l.length := by simp [L,Nat.add_assoc]
  let f : Fin t ⊕ Fin B ⊕ Fin l.length → Fin L.length := Sum.elim
    (fun i => ⟨i.val,by omega⟩) (Sum.elim (fun i => ⟨t+i.val,by omega⟩)
      (fun i => ⟨t+B+i.val,by omega⟩))
  have hj : Function.Injective f := by
    rintro (i|i|i) (j|j|j) <;> simp [f,Fin.ext_iff] <;> omega
  have hb : Function.Bijective f := by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨hj,?_⟩
    simp [hl,Nat.add_assoc]
  refine ⟨f,hb.2,?_⟩
  rintro (i|i|i) <;> simp only [List.get_eq_getElem,f,Sum.elim_inr,Sum.elim_inl]
  · rw [List.getElem_append_left (by simp; omega),List.getElem_append_left (by simp),
      List.getElem_replicate]
  · rw [List.getElem_append_left (by simp),List.getElem_append_right (by simp),
      List.getElem_replicate]
  · rw [List.getElem_append_right (by simp)]
    simp

theorem from_list {x y : List ℕ} {l : List (List ℕ)}
    (hg : Good (fun i : Fin (List.replicate t x ++ List.replicate B y ++ l).length =>
      Binary.masks p n ((List.replicate t x ++ List.replicate B y ++ l).get i)) r) :
    Good (family t B (Binary.masks p n x) (Binary.masks p n y)
      (fun i => Binary.masks p n (l.get i))) r := by
  obtain ⟨f,hf,he⟩ := block_index t B x y l
  obtain ⟨g,hg⟩ := hg
  refine ⟨g ∘ f,hg.trans (Submodule.finrank_mono (iSup_le ?_))⟩
  intro i
  obtain ⟨j,rfl⟩ := hf i
  apply le_iSup_of_le j
  simp only [he]
  rcases j with (_|_|_) <;> exact le_rfl

#print axioms join
end TR31.Opening
