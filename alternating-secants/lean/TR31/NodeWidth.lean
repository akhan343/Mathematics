module
public import TR31.NodeCheck
public import TR31.NodeDual

/-! # Widths of the individual groups and of mixed orbit lists -/
@[expose] public section
noncomputable section
namespace TR31.Node
open Orbit Module
open Binary (masks nodup_masks_of_rank)
variable {p n : ℕ}

lemma nodup_stars (hp : 0<p) (hn : p<n) : (stars p n).Nodup := by
  obtain _|p := p
  · omega
  obtain ⟨u,hu,he⟩ := masks_stars hn
  apply nodup_masks_of_rank (p:=p+1) (n:=n)
  rw [he,length_stars,Transfer.star_rank hu]
  omega

lemma nodup_faces (hp : 0<p) (hn : p<n) : (faces p n).Nodup := by
  obtain ⟨u,hu,he⟩ := masks_faces hp hn
  apply nodup_masks_of_rank (p:=p) (n:=n)
  rw [he,length_faces hn.le,Transfer.faces_rank hu]

lemma Valid.nodup {u : Node} (h : u.Valid) : ∀ g ∈ u.shapes, g.Nodup := by
  intro g hg
  simp only [Node.shapes,List.mem_append,List.mem_replicate] at hg
  rcases hg with (((((⟨_,rfl⟩|⟨_,rfl⟩)|⟨_,rfl⟩)|⟨_,rfl⟩)|hg))
  · exact nodup_tangent h.1 h.2.1
  · exact nodup_stars h.1 h.2.1
  · exact nodup_faces h.1 h.2.1
  · simp
  · obtain ⟨a,ha,hg⟩ := List.mem_flatMap.mp hg
    rw [(List.mem_replicate.mp hg).2]
    exact (h.2.2 _ ha).2

lemma shape_lengths (u : Node) (hn : u.a ≤ u.n) :
    u.shapes.map List.length = u.sizes.flatMap fun (d,k) => List.replicate k d := by
  simp [shapes,sizes,length_tangent,length_stars,length_faces hn,expand,List.map_flatMap,
    List.flatMap_map]

lemma width_eq (u : Node) (h : u.Valid) (i : Fin u.shapes.length) :
    finrank ℂ (masks u.a u.n (u.shapes.get i)) = (u.shapes.get i).length :=
  Binary.finrank_masks (h.shapes _ (List.get_mem _ i)) (h.nodup _ (List.get_mem _ i))

lemma sizes_mem (u : Node) (h : u.Valid) (i : Fin u.shapes.length) :
    ∃ k, (finrank ℂ (masks u.a u.n (u.shapes.get i)),k) ∈ u.sizes ∧ k ≠ 0 := by
  rw [width_eq u h]
  have hm := List.mem_map_of_mem (f:=List.length) (List.get_mem u.shapes i)
  rw [shape_lengths u h.2.1.le] at hm
  obtain ⟨⟨d,k⟩,hd,hk⟩ := List.mem_flatMap.mp hm
  obtain ⟨hne,rfl⟩ := List.mem_replicate.mp hk
  exact ⟨k,hd,hne⟩

lemma sum_sizes (l : List (ℕ × ℕ)) (f : ℕ → ℕ) :
    ((l.flatMap fun (d,k) => List.replicate k d).map f).sum =
    (l.map fun (d,k) => f d*k).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => rcases a with ⟨d,k⟩; simp [ih,mul_comm]

lemma lengths_sum (u : Node) (hn : u.a ≤ u.n) (f : ℕ → ℕ) :
    ((u.shapes.map List.length).map f).sum =
    (u.sizes.map (fun (d,k) => f d*k)).sum := by
  rw [shape_lengths u hn,sum_sizes]

lemma sizes_sum (u : Node) (hu : u.Valid) (f : ℕ → ℕ) :
    (∑ i : Fin u.shapes.length, f (finrank ℂ (masks u.a u.n (u.shapes.get i)))) =
    (u.sizes.map (fun (d,k) => f d*k)).sum := by
  rw [← lengths_sum u hu.2.1.le,← List.sum_ofFn]
  simp only [width_eq u hu]
  congr 1
  conv => rhs; rw [← List.ofFn_get u.shapes,List.map_ofFn,List.map_ofFn]
  rfl

lemma weight_dual (u : Node) (hn : u.a ≤ u.n) : u.complement.weight = u.weight := by
  simp [weight,sizes,complement,Binary.complement,Function.comp_def,Nat.sub_sub_self hn]
  ring

theorem Independent.dual {u : Node} (h : u.Independent) (hu : u.Valid) :
    u.complement.Independent := by
  rw [Independent,weight_dual u hu.2.1.le]
  exact lower.dual h hu

#print axioms sizes_sum
#print axioms Independent.dual
end TR31.Node
