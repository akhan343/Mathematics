module
public import TR31.NodeWidth
public import TR31.OrbitPrefix

/-! # Checking stationary intersection leaves in compressed orbit trees -/
@[expose] public section
noncomputable section
namespace TR31.Node
open Orbit Module
open Binary (masks)

lemma largest_bound {u : Node} {d k : ℕ} (h : (d,k) ∈ u.sizes) (hk : k ≠ 0) :
    d ≤ u.largest := by
  unfold largest
  generalize u.sizes = l at h ⊢
  induction l with
  | nil => simp at h
  | cons a l ih =>
    obtain ⟨e,m⟩ := a
    rw [List.foldr_cons]
    rcases List.mem_cons.mp h with he|he
    · cases he
      simpa only [ite_eq_right hk] using le_max_left d
        (List.foldr (fun (d,k) z => if k = 0 then z else max d z) 0 l)
    · dsimp
      split
      · exact ih he
      · exact le_max_of_le_right (ih he)

lemma largest_width (u : Node) (hu : u.Valid) (i : Fin u.shapes.length) :
    finrank ℂ (masks u.a u.n (u.shapes.get i)) ≤ u.largest := by
  obtain ⟨k,hk,hk'⟩ := sizes_mem u hu i
  exact largest_bound hk hk'

theorem «prefix» {u : Node} (h : u.Valid) (hc : u.prefixCheck = true) : u.Independent := by
  let S := fun i : Fin u.shapes.length => masks u.a u.n (u.shapes.get i)
  have hi : Good (fun i : { _j : Fin u.shapes.length // False } => S i) 0 :=
    ⟨fun _ => LinearEquiv.refl _ _,Nat.zero_le _⟩
  have hr (i : Fin u.shapes.length) :
      let d := finrank ℂ (S i)
      u.above d ≤ d ∨ u.above d-d+(d-1)*u.largest < u.n.choose u.a := by
    obtain ⟨k,hk,hk'⟩ := sizes_mem u h i
    simp only [prefixCheck,Bool.and_eq_true,List.all_eq_true] at hc
    have hm := hc.2 _ hk
    simpa [hk',Layered.fast_eq,S] using hm
  have hh := Orbit.prefix S (fun _ => False) hi (largest_width u h) (by
    intro i _
    simp only [not_false_eq_true,true_and,Nat.zero_add]
    have he := sizes_sum u h (fun d => if finrank ℂ (S i) ≤ d then d else 0)
    simpa only [S,he,above] using hr i)
  have hw := sizes_sum u h id
  simpa only [Independent,lower,not_false_eq_true,ite_true,Nat.zero_add,S,show
    (∑ i, finrank ℂ (S i)) = u.weight from hw] using hh

#print axioms «prefix»
end TR31.Node
