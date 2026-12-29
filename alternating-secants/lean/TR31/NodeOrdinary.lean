module
public import TR31.NodeCoordinate

/-! # Orbit equivalence for ordinary kinds and their coordinate masks -/
@[expose] public section
noncomputable section
namespace TR31.Orbit
open Module exteriorPower
open Transfer (V frame_equiv move_tangent move_star move_faces)
variable {p n : ℕ} {S T U : Space p n}

def Same (S T : Space p n) := ∃ g, move g S = T

@[refl] lemma Same.refl (S : Space p n) : Same S S :=
  ⟨LinearEquiv.refl _ _,move_one _⟩

@[symm] lemma Same.symm (h : Same S T) : Same T S := by
  obtain ⟨g,rfl⟩ := h
  exact ⟨g.symm,by simp [move_trans]⟩

@[trans] lemma Same.trans (h : Same S T) (k : Same T U) : Same S U := by
  obtain ⟨g,rfl⟩ := h
  obtain ⟨f,rfl⟩ := k
  exact ⟨g.trans f,(move_trans _ _ _).symm⟩

lemma Same.preserve (h : Same S T) : Preserves [S] [T] := by
  obtain ⟨g,hg⟩ := h.symm
  exact Preserves.single ⟨g,hg.ge⟩

lemma Same.run (h : Same S T) (k : ℕ) :
    Preserves (List.replicate k S) (List.replicate k T) := by
  obtain ⟨g,hg⟩ := h.symm
  exact Preserves.replicate ⟨g,hg.ge⟩ k

lemma same_tangent {u v : Fin p → V n} (hu : LinearIndependent ℂ u)
    (hv : LinearIndependent ℂ v) : Same (wedgeTangent ℂ u) (wedgeTangent ℂ v) := by
  obtain ⟨g,rfl⟩ := frame_equiv hu hv
  exact ⟨g,move_tangent g u⟩

lemma same_stars {u v : Fin p → V n} (hu : LinearIndependent ℂ u)
    (hv : LinearIndependent ℂ v) : Same (Transfer.star u) (Transfer.star v) := by
  obtain ⟨g,rfl⟩ := frame_equiv hu hv
  exact ⟨g,move_star g u⟩

lemma same_faces {u v : Fin (p+1) → V n} (hu : LinearIndependent ℂ u)
    (hv : LinearIndependent ℂ v) : Same (Transfer.faces u) (Transfer.faces v) := by
  obtain ⟨g,rfl⟩ := frame_equiv hu hv
  exact ⟨g,move_faces g u⟩

lemma same_lines {u v : Fin p → V n} (hu : LinearIndependent ℂ u)
    (hv : LinearIndependent ℂ v) :
    Same (Submodule.span ℂ {ιMulti ℂ p u}) (Submodule.span ℂ {ιMulti ℂ p v}) := by
  obtain ⟨g,rfl⟩ := frame_equiv hu hv
  refine ⟨g,?_⟩
  rw [move,Submodule.map_span,Set.image_singleton,map_apply_ιMulti]
  rfl

lemma good_get_map {α : Type} (L : List α) (F : α → Space p n) (r : ℕ) :
    Good (List.map F L).get r ↔ Good (fun i => F (L.get i)) r := by
  let e : Fin L.length ≃ Fin (List.map F L).length := finCongr (by simp)
  have h (i) : F (L.get i) = (List.map F L).get (e i) := by simp [e]
  constructor
  · rintro ⟨g,hg⟩
    have hr := (Covers.reindex _ e h).mpr (show Covers (List.map F L).get
      (Span (List.map F L).get g) from ⟨g,le_rfl⟩)
    obtain ⟨f,hf⟩ := hr
    exact ⟨f,hg.trans (Submodule.finrank_mono hf)⟩
  · rintro ⟨g,hg⟩
    have hr := (Covers.reindex _ e h).mp (show Covers (fun i => F (L.get i))
      (Span (fun i => F (L.get i)) g) from ⟨g,le_rfl⟩)
    obtain ⟨f,hf⟩ := hr
    exact ⟨f,hg.trans (Submodule.finrank_mono hf)⟩

end TR31.Orbit

namespace TR31.Node
open Orbit Module exteriorPower
open Transfer (V)
open Binary (masks)
variable {p n t s b f r : ℕ} {e : Runs}

lemma as_tangent {u : Fin p → V n} (hu : LinearIndependent ℂ u) (hp : 0<p) (hn : p<n) :
    Same (masks p n (tangent p n)) (wedgeTangent ℂ u) := by
  obtain ⟨v,hv,he⟩ := masks_tangent hp hn
  rw [he]
  exact same_tangent hv hu

lemma as_stars {u : Fin p → V n} (hu : LinearIndependent ℂ u) (hn : p+1<n) :
    Same (masks (p+1) n (stars (p+1) n)) (Transfer.star u) := by
  obtain ⟨v,hv,he⟩ := masks_stars hn
  rw [he]
  exact same_stars hv hu

lemma as_faces {u : Fin (p+1) → V n} (hu : LinearIndependent ℂ u) (hp : 0<p) (hn : p<n) :
    Same (masks p n (faces p n)) (Transfer.faces u) := by
  obtain ⟨v,hv,he⟩ := masks_faces hp hn
  rw [he]
  exact same_faces hv hu

lemma as_point {u : Fin p → V n} (hu : LinearIndependent ℂ u) (hn : p≤n) :
    Same (masks p n [full p]) (Submodule.span ℂ {ιMulti ℂ p u}) := by
  obtain ⟨v,hv,he⟩ := masks_point hn
  rw [he]
  exact same_lines hv hu

lemma lower_iff (U : Node) (r : ℕ) : U.lower r ↔ Good U.spaces.get r :=
  (good_get_map U.shapes (masks U.a U.n) r).symm

def rest (p n : ℕ) (e : Runs) := (expand e).map (masks p n)

def blocks (t s b f : ℕ) (T S B F : Space p n) (e : Runs) :=
  List.replicate t T ++ List.replicate s S ++ List.replicate b B ++
  List.replicate f F ++ rest p n e

lemma spaces_eq (p n t s b f : ℕ) (e : Runs) :
    (Node.mk p n t s b f e).spaces =
    blocks t s b f (masks p n (tangent p n)) (masks p n (stars p n))
      (masks p n (faces p n)) (masks p n [full p]) e := by
  simp [spaces,shapes,blocks,rest]

lemma lower.ordinary {u : Fin (p+1) → V n} {v : Fin p → V n}
    {w : Fin (p+2) → V n} {l : Fin (p+1) → V n}
    (h : (Node.mk (p+1) n t s b f e).lower r) (hn : p+1<n)
    (hu : LinearIndependent ℂ u) (hv : LinearIndependent ℂ v)
    (hw : LinearIndependent ℂ w) (hl : LinearIndependent ℂ l) :
    Good (blocks t s b f (wedgeTangent ℂ u) (Transfer.star v)
      (Transfer.faces w) (Submodule.span ℂ {ιMulti ℂ (p+1) l}) e).get r := by
  rw [lower_iff,spaces_eq] at h
  apply Preserves.good _ h
  exact (((((as_tangent hu (by omega) hn).run t).append
    ((as_stars hv hn).run s)).append ((as_faces hw (by omega) hn).run b)).append
      ((as_point hl hn.le).run f)).append (Preserves.refl _)

lemma Valid.shapes {u : Node} (h : u.Valid) : ∀ g ∈ u.shapes, Binary.Valid u.a u.n g := by
  intro g hg
  simp only [Node.shapes,List.mem_append,List.mem_replicate] at hg
  rcases hg with (((((⟨_,rfl⟩|⟨_,rfl⟩)|⟨_,rfl⟩)|⟨_,rfl⟩)|hg))
  · exact valid_tangent h.1 h.2.1
  · exact valid_stars h.1 h.2.1
  · exact valid_faces h.1 h.2.1
  · exact valid_point h.2.1.le
  · obtain ⟨a,ha,hg⟩ := List.mem_flatMap.mp hg
    rw [(List.mem_replicate.mp hg).2]
    exact (h.2.2 _ ha).1

#print axioms lower.ordinary
end TR31.Node
