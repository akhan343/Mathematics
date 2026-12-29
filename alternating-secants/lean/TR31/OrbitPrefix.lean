module
public import TR31.OrbitEnough

/-! # Stationary intersection tests with a prescribed initial sample -/
@[expose] public section
noncomputable section
namespace TR31.Stationary.General
open Module
variable {α K V : Type} [DecidableEq α] [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
variable {X : Family α K V} {d : α → ℕ} {r D : ℕ}

/-- A lower bound suffices for the initial rank, even without independence. -/
lemma prefix_lower (g : General X d) {x : Label α} {T : Samples α}
    (hx : x ∉ T) (hD : ∀ a ∈ T, d a.1 ≤ D) (hd : d x.1 ≤ D)
    (h : r ≤ rank X T) (hr : r+(d x.1-1)*D < finrank K V) :
    r+d x.1 ≤ rank X (insert x T) := by
  have hi := g.insert_rank T x
  have hl := g.overlap_le T x
  by_contra! hc
  have hp : 0 < overlap X x T := by omega
  have hj : rank X T + (d x.1-overlap X x T)*D < finrank K V := by
    have hh : d x.1-1 = overlap X x T-1 + (d x.1-overlap X x T) := by omega
    rw [hh,Nat.add_mul] at hr
    have := Nat.mul_le_mul_left (overlap X x T-1) (show 1 ≤ D by omega)
    omega
  have := g.force _ hx hD hp hj
  omega

lemma ordered (g : General X d) (T S : Samples α)
    (h : r ≤ rank X T) (hd : Disjoint T S)
    (hD : ∀ x ∈ T ∪ S, d x.1 ≤ D)
    (hr : ∀ x ∈ S, let w := r+weight (fun i => if d x.1 ≤ d i then d i else 0) S
      w ≤ d x.1 ∨ w-d x.1+(d x.1-1)*D < finrank K V) :
    r + weight d S ≤ rank X (T ∪ S) := by
  by_cases he : S.Nonempty
  · obtain ⟨x,hx,hl⟩ := Finset.exists_min_image S (fun a => d a.1) he
    have hw : weight (fun i => if d x.1 ≤ d i then d i else 0) S = weight d S :=
      Finset.sum_congr rfl (fun i hi => ite_eq_left (hl i hi))
    have hu : x ∉ T ∪ S.erase x := by
      simp [Finset.disjoint_right.mp hd hx]
    have ha : T ∪ S.erase x ⊆ T ∪ S := Finset.union_subset_union (Finset.Subset.refl _) (Finset.erase_subset x S)
    have hf : T ∪ S = insert x (T ∪ S.erase x) := by
      rw [← Finset.union_insert,Finset.insert_erase hx]
    have ih := ordered g T (S.erase x) h (Disjoint.mono_right (Finset.erase_subset _ _) hd)
      (fun i hi => hD i (ha hi)) (by
        intro y hy
        have hb := hr y (Finset.mem_erase.mp hy).2
        have hw' (f : α → ℕ) : weight f (S.erase x) ≤ weight f S :=
          Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)
        have := hw' (fun i => if d y.1 ≤ d i then d i else 0)
        dsimp at hb ⊢
        omega)
    have hi := hr x hx
    dsimp only at hi
    rw [hw] at hi
    rcases hi with hi|hi
    · have hx' : x ∈ T ∪ S := Finset.mem_union_right _ hx
      exact hi.trans ((g.dim x).ge.trans (Submodule.finrank_mono (Finset.le_sup hx')))
    · have hq := weight_insert d (Finset.notMem_erase x S)
      rw [Finset.insert_erase hx] at hq
      rw [hf,hq,add_comm (d x.1),← add_assoc]
      exact g.prefix_lower hu (fun i hi => hD i (ha hi))
        (hD x (Finset.mem_union_right _ hx)) ih (by omega)
  · have : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp he
    simpa [this,weight] using h
termination_by S.card
decreasing_by exact Finset.card_erase_lt_of_mem hx

end TR31.Stationary.General

namespace TR31.Orbit
open Module Stationary Stationary.Polynomial Stationary.Exterior
variable {α : Type} {p n : ℕ} [Fintype α]

lemma le_filter [DecidableEq α] (S : α → Space p n) (Q : α → Prop) [DecidablePred Q]
    {r : ℕ} (h : Good (fun i : {a // Q a} => S i) r) :
    r ≤ Stationary.rank (generic (P S)) ((labels α).filter (fun i => Q i.1)) := by
  obtain ⟨f,hf⟩ := h
  let g : α → Auto n := fun a => if ha : Q a then f ⟨a,ha⟩ else LinearEquiv.refl _ _
  let u : inputs α n → ℂ := fun x => point (LinearMap.toMatrix' (g x.1.1).toLinearMap) x.2
  have he (a : α) : (fromMatrices u a).mulVecLin = (g a).toLinearMap := by
    apply LinearMap.ext
    intro x
    exact LinearMap.toMatrix'_mulVec (g a).toLinearMap x
  apply le_trans _ (Polynomial.rank_le _ (Function.curry u) _)
  rw [Stationary.rank, P,realized_eq]
  rw [← (coord ℂ p n).finrank_map_eq (Span _ f),Span,Submodule.map_iSup] at hf
  apply hf.trans
  apply Submodule.finrank_mono
  apply iSup_le
  intro a
  apply le_trans _ (Finset.le_sup (f:=fun x : Label α =>
      (source (columns S) x.1).map (action p (matrix (Function.curry u x))))
    (show (a.val,0) ∈ (labels α).filter (fun i => Q i.1) from
      Finset.mem_filter.mpr ⟨mem_labels _,a.property⟩))
  change (move (f a) (S a.val)).map (coord ℂ p n).toLinearMap ≤
    (source (columns S) a.val).map (action p (fromMatrices u a.val))
  have hga : g a.val = f a := by simp [g,a.property]
  rw [← hga,columns_span,move,← Submodule.map_comp,← Submodule.map_comp]
  refine le_of_eq ?_
  congr 1
  ext v
  simp [action,he]

theorem «prefix» (S : α → Space p n) (Q : α → Prop) [DecidablePred Q] {r D : ℕ}
    (h : Good (fun i : {a // Q a} => S i) r)
    (hD : ∀ i, finrank ℂ (S i) ≤ D)
    (hr : ∀ i, ¬ Q i → let d := finrank ℂ (S i)
      let w := r + ∑ j, if ¬ Q j ∧ d ≤ finrank ℂ (S j) then finrank ℂ (S j) else 0
      w ≤ d ∨ w-d+(d-1)*D < n.choose p) :
    Good S (r+ ∑ j, if ¬ Q j then finrank ℂ (S j) else 0) := by
  classical
  obtain ⟨g,hg,_⟩ := shared_best S S
  refine ⟨g,?_⟩
  rw [hg,best]
  let A := (labels α).filter (fun i => Q i.1)
  let B := (labels α).filter (fun i => ¬ Q i.1)
  have hu : A ∪ B = labels α := Finset.filter_union_filter_not_eq _ _
  have hw (f : α → ℕ) : weight f B = ∑ j, if ¬ Q j then f j else 0 := by
    unfold B
    rw [← weight_labels (fun j => if ¬ Q j then f j else 0),weight,weight,Finset.sum_filter]
  have hd : Disjoint A B := Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hh := (orbit_general (columns S)).ordered A B (le_filter S Q h) hd
    (D:=D) (fun a _ => by rw [columns_width]; exact hD _) (by
      intro i hi
      have hr' := hr i.1 (Finset.mem_filter.mp hi).2
      dsimp only
      rw [hw,finrank_pi,rows_card]
      simpa only [columns_width,ite_and] using hr')
  rw [hu,hw] at hh
  simpa only [columns_width,P] using hh

#print axioms «prefix»
end TR31.Orbit
