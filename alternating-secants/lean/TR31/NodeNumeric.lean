module
public import TR31.NodeWidth
public import TR31.BinaryGood
public import TR31.BinaryBatch
public import TR31.OrbitFund

/-! # Numerical leaves and free points in coordinate orbit trees -/
@[expose] public section
noncomputable section
namespace TR31.Orbit
open Module
variable {p n r t : ℕ}

lemma Good.free {l : List (Space p n)} {L : Space p n}
    (h : Good l.get r) (hl : finrank ℂ L = 1)
    (ht : r+t ≤ n.choose p) : Good (l ++ List.replicate t L).get (r+t) := by
  obtain ⟨g,hg⟩ := h
  obtain ⟨f,hf⟩ := free_lines _ _ hl hg ht
  have ht' : Shows (List.replicate t L) (⨆ i, move (f i) L) := by
    let e : Fin t ≃ Fin (List.replicate t L).length := finCongr (by simp)
    exact (Covers.reindex (F:=fun _ => L) _ e (fun i => by simp)).mp ⟨f,le_rfl⟩
  obtain ⟨k,hk⟩ := (Shows.append _ _ _).mpr ⟨_,_,⟨g,le_rfl⟩,ht',le_rfl⟩
  exact ⟨k,hf.trans (Submodule.finrank_mono hk)⟩

end TR31.Orbit

namespace TR31.Node
open Orbit Module
open Binary (masks)

lemma weight_without (u : Node) : u.without.weight+u.f = u.weight := by
  simp [weight,without,sizes]; omega

lemma shape_weight (u : Node) (hn : u.a ≤ u.n) :
    (u.shapes.map List.length).sum = u.weight := by
  simpa [weight] using lengths_sum u hn id

lemma Independent.restore {u : Node} (h : u.without.Independent)
    (hu : u.a ≤ u.n) (hc : u.weight ≤ u.n.choose u.a) : u.Independent := by
  have hi : (u.without.shapes ++ List.replicate u.f [full u.a]).Perm u.shapes := by
    simp only [without,shapes,List.replicate_zero,List.append_nil,List.append_assoc]
    apply List.Perm.append_left
    apply List.Perm.append_left
    apply List.Perm.append_left
    exact List.perm_append_comm
  have hl : finrank ℂ (masks u.a u.n [full u.a]) = 1 :=
    Binary.finrank_masks (valid_point hu) (by simp)
  rw [Independent,lower_iff] at h ⊢
  rw [← weight_without] at hc ⊢
  apply (Preserves.perm (hi.map (masks u.a u.n))).good
  rw [List.map_append,List.map_replicate]
  exact h.free hl hc

theorem numeric_rank {p n : ℕ} [NeZero n] {G : List (List ℕ)}
    (v : ∀ g ∈ G, Binary.Valid p n g)
    (h : Binary.Independent p n (G.mergeSort fun g h => decide (g ≤ h))) :
    Good (G.map (masks p n)).get (G.map List.length).sum := by
  have hs := List.mergeSort_perm G (fun g h => decide (g ≤ h))
  have hr := Binary.good_of_independent (fun g hg => v g (hs.mem_iff.mp hg)) h
  rw [Binary.count_columns,Binary.count,(hs.map List.length).sum_eq] at hr
  apply (Preserves.perm (hs.map (masks p n))).good
  rw [good_get_map]
  exact hr

theorem numeric_sound {u : Node} [NeZero u.n]
    (h : u.Valid) (hc : u.weight ≤ Layered.fast u.n u.a)
    (hg : Binary.Independent (min u.a (u.n-u.a)) u.n u.numeric) : u.Independent := by
  rw [Layered.fast_eq] at hc
  apply Independent.restore _ h.2.1.le hc
  have hv : u.without.Valid := h
  unfold numeric at hg
  by_cases he : u.a ≤ u.n-u.a
  · rw [min_eq_left he] at hg
    simp only [ite_eq_left he] at hg
    rw [Independent,lower_iff,← shape_weight u.without h.2.1.le]
    exact numeric_rank (n:=u.n) (p:=u.a) hv.shapes hg
  · rw [min_eq_right (by omega)] at hg
    simp only [ite_eq_right he] at hg
    have hr := numeric_rank (by
      intro g hmem
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hmem
      intro x hx
      exact Binary.valid_complement (hv.shapes k hk) x (List.mem_reverse.mp hx)) hg
    rw [List.map_map,List.map_map] at hr
    simp only [Function.comp_def,List.length_reverse,Binary.complement,
      List.length_map] at hr
    rw [Independent,lower,← shape_weight u.without h.2.1.le]
    apply Binary.dual_good (q:=u.n-u.a) (by have := h.2.1; change u.n=u.a+(u.n-u.a); omega)
      u.without.shapes.get (fun i => hv.shapes _ (List.get_mem _ _))
    rw [good_get_map] at hr
    simp only [Binary.masks_reverse] at hr
    exact hr

#print axioms numeric_sound
end TR31.Node
