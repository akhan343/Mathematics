module
public import TR31.NodeOrdinary

/-! # Simultaneous complementing of all shapes in an orbit list -/
@[expose] public section
noncomputable section
namespace TR31.Node
open Orbit
open Binary (masks masks_reverse valid_complement complement_complement)
variable {p n t s b f r : ℕ} {e : Runs}

lemma dual_tangent (hp : 0<p) (hn : p<n) :
    Same (masks (n-p) n (Binary.complement n (tangent p n)))
      (masks (n-p) n (tangent (n-p) n)) := by
  obtain ⟨u,hu,he⟩ := tangent_complement hp hn
  rw [he]
  exact (as_tangent hu (by omega) (by omega)).symm

lemma dual_stars (hn : p ≤ n) :
    masks (n-p) n (Binary.complement n (stars p n)) = masks (n-p) n (faces (n-p) n) := by
  rw [faces,masks_reverse,Nat.sub_sub_self hn]

lemma dual_faces (p n : ℕ) :
    masks (n-p) n (Binary.complement n (faces p n)) = masks (n-p) n (stars (n-p) n) := by
  have h (g : List ℕ) : Binary.complement n g.reverse = (Binary.complement n g).reverse :=
    List.map_reverse
  rw [faces,h,masks_reverse,complement_complement]

lemma dual_point (hn : p ≤ n) :
    Same (masks (n-p) n (Binary.complement n [full p]))
      (masks (n-p) n [full (n-p)]) := by
  obtain ⟨u,hu,he⟩ := Binary.one_geometry (valid_complement (valid_point hn)) (by simp [Binary.complement])
  rw [he]
  exact (as_point hu (by omega)).symm

def flipRuns (n : ℕ) (e : Runs) : Runs :=
  e.map (fun (g,k) => ((Binary.complement n g).reverse,k))

lemma dual_rest (p n : ℕ) (e : Runs) :
    (expand e).map (fun g => masks p n (Binary.complement n g)) = rest p n (flipRuns n e) := by
  induction e with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨g,k⟩
    simp only [expand,rest,flipRuns,List.flatMap_cons,List.map_cons,List.map_append,
      List.map_replicate,masks_reverse] at ih ⊢
    rw [ih]

lemma dual_spaces {u : Node} (hu : u.Valid) :
    Preserves (u.shapes.map (fun g => masks (u.n-u.a) u.n (Binary.complement u.n g)))
      u.complement.spaces := by
  obtain ⟨a,n,t,s,b,f,e⟩ := u
  have hp : 0<a := hu.1
  have hn : a<n := hu.2.1
  change Preserves ((Node.mk a n t s b f e).shapes.map
    (fun g => masks (n-a) n (Binary.complement n g)))
    (Node.mk (n-a) n t b s f (flipRuns n e)).spaces
  rw [spaces_eq]
  simp only [shapes,List.map_append,List.map_replicate,blocks,
    dual_stars hn.le,dual_faces,dual_rest]
  apply Preserves.append _ (Preserves.refl _)
  apply Preserves.append _ ((dual_point hn.le).run f)
  rw [List.append_assoc,List.append_assoc]
  exact ((dual_tangent hp hn).run t).append (Preserves.perm List.perm_append_comm)

theorem lower.dual {u : Node} {r : ℕ} (h : u.lower r) (hu : u.Valid) :
    u.complement.lower r := by
  rw [lower_iff]
  apply (dual_spaces hu).good
  rw [good_get_map]
  let G := fun i => Binary.complement u.n (u.shapes.get i)
  apply Binary.dual_good (q:=u.a) (by have := hu.2.1; omega) G
  · exact fun i => valid_complement (hu.shapes _ (List.get_mem _ _))
  · simp only [G,complement_complement]
    exact h

#print axioms lower.dual
end TR31.Node
