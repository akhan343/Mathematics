module
public import TR31.TransferStar

/-! Ordinary and opposite hyperplane cuts. The second case works directly
with codimension-one faces and needs no exterior duality. -/

@[expose] public section
noncomputable section
namespace TR31.Transfer
open Module exteriorPower Orbit
variable {p n b : ℕ}

theorem standard {u : Fin (p+1) → V (n+1)} {s : Fin p → V (n+1)}
    (hu : LinearIndependent ℂ u) (hs : LinearIndependent ℂ s)
    (hn : n=p+b) (hp : 2 ≤ p) (hb : 1 ≤ b) :
    Standard b (wedgeTangent ℂ u) (star s) where
  x := ordinary_avoids hu hn hb
  y := ordinary_through hu hn (by omega)
  z := star_free hs hn
  w := star_whole hs hn (by omega)
  t := star_pair hs hn hp hb

theorem project_faces (s : Fin (p+2) → V (n+1)) :
    (faces s).map (forget (p+1) n) = faces (tail n ∘ s) := by
  unfold forget faces
  rw [Submodule.map_span,← Set.range_comp]
  simp only [Function.comp_def,map_apply_ιMulti]

def incline (a : V n) (u : Fin (p+1) → V n) : Fin (p+2) → V (n+1) :=
  Fin.cons (inc n a) (Fin.cons (e n + inc n (u 0)) (inc n ∘ Fin.tail u))

theorem incline_project (a : V n) (u : Fin (p+1) → V n) :
    tail n ∘ incline a u = Fin.cons a u := by
  funext j
  cases j using Fin.cases with
  | zero => rfl
  | succ j =>
    cases j using Fin.cases <;> simp [incline,Fin.tail]

theorem pair_direction (a c : V n) (u : Fin (p+1) → V n) :
    front p n (ιMulti ℂ p (Fin.tail u)) ∈
      faces (inc n ∘ Fin.cons a u) ⊔ faces (incline c u) := by
  have h₀ : inside (p+1) n (ιMulti ℂ (p+1) u) ∈ faces (inc n ∘ Fin.cons a u) := by
    rw [inside_apply]
    exact Submodule.subset_span ⟨0,rfl⟩
  have h₁ : front p n (ιMulti ℂ p (Fin.tail u)) + inside (p+1) n (ιMulti ℂ (p+1) u) ∈
      faces (incline c u) := by
    have he : ιMulti ℂ (p+1) (Fin.cons (inc n (u 0)) (inc n ∘ Fin.tail u)) =
        inside (p+1) n (ιMulti ℂ (p+1) u) := by
      rw [inside_apply,← cons_map,Fin.cons_self_tail]
    rw [← he,front_apply,← prepend_apply (e n),← prepend_apply (inc n (u 0)),
      ← LinearMap.add_apply,← map_add,prepend_apply]
    exact Submodule.subset_span ⟨0,rfl⟩
  have h := Submodule.sub_mem (faces (inc n ∘ Fin.cons a u) ⊔ faces (incline c u))
    (Submodule.mem_sup_right h₁) (Submodule.mem_sup_left h₀)
  rwa [add_sub_cancel_right] at h

theorem face_split {u : Fin (p+1) → V n} (hu : LinearIndependent ℂ u) :
    ∃ (w w' : Fin (p+2) → V (n+3)), LinearIndependent ℂ w ∧ LinearIndependent ℂ w' ∧
      Forward (faces w ⊔ faces w') (2*(p+1)+1) 1 := by
  let a := e (n+1)
  let c := inc (n+1) (e n)
  let z := inc (n+1) ∘ inc n ∘ u
  let w := inc (n+2) ∘ Fin.cons a z
  let w' := incline c z
  have ha : LinearIndependent ℂ (Fin.cons a z) := upFrame_li (independent_inc hu)
  have hc : LinearIndependent ℂ (Fin.cons c z) := by
    have h := independent_inc (upFrame_li hu)
    rw [upFrame,cons_map] at h
    exact h
  have hw : LinearIndependent ℂ w' := by
    apply LinearIndependent.of_comp (tail (n+2))
    rw [show w' = incline c z by rfl,incline_project]
    exact hc
  let X := (faces (upFrame u)).map (inside (p+1) (n+1)) ⊔
    (faces (inc n ∘ u)).map (front p (n+1))
  let Y := Submodule.span ℂ {ιMulti ℂ p (Fin.tail z)}
  refine ⟨w,w',independent_inc ha,hw,X,Y,?_,?_,?_,?_⟩
  · rw [Submodule.map_sup,project_faces,project_faces]
    have hw' : tail (n+2) ∘ w' = Fin.cons c z := incline_project _ _
    have hw₀ : tail (n+2) ∘ w = Fin.cons a z := rfl
    rw [hw₀,hw']
    apply sup_le
    · apply le_sup_of_le_right
      have h := faces_avoids (upFrame u)
      rw [upFrame,cons_map] at h
      exact h
    · exact le_sup_of_le_left (le_sup_right.trans (faces_through (inc n ∘ u)))
  · rw [Submodule.map_span,Set.image_singleton,Submodule.span_singleton_le_iff_mem]
    exact pair_direction a c z
  · unfold X
    rw [sum_rank,faces_rank (upFrame_li hu),faces_rank (independent_inc hu)]
    omega
  · exact finrank_span_singleton (simple_ne
      ((independent_inc (independent_inc hu)).comp _ (Fin.succ_injective _)))

theorem face_pair {s : Fin (p+2) → V (n+1)} (hs : LinearIndependent ℂ s)
    (hn : n=p+b) (hb : 3 ≤ b) :
    ∃ g h, Forward (move g (faces s) ⊔ move h (faces s)) (2*(p+1)+1) 1 := by
  obtain ⟨k,rfl⟩ : ∃ k, n = k+2 := ⟨n-2,by omega⟩
  obtain ⟨u,hu⟩ := independent_frame (show p+1 ≤ k by omega)
  obtain ⟨w,w',hw,hw',hf⟩ := face_split hu
  obtain ⟨g,hg⟩ := frame_equiv hs hw
  obtain ⟨f,hh⟩ := frame_equiv hs hw'
  exact ⟨g,f,by rw [move_faces,move_faces,hg,hh]; exact hf⟩

theorem costandard {u : Fin (p+1) → V (n+1)} {s : Fin (p+2) → V (n+1)}
    (hu : LinearIndependent ℂ u) (hs : LinearIndependent ℂ s)
    (hn : n=p+b) (hp : 1 ≤ p) (hb : 3 ≤ b) :
    CoStandard b (wedgeTangent ℂ u) (faces s) where
  x := by rw [mul_comm b]; exact ordinary_through hu hn hp
  y := by rw [mul_comm (b-1)]; exact ordinary_avoids hu hn (by omega)
  z := faces_free hs hn (by omega)
  w := faces_whole hs hn (by omega)
  t := face_pair hs hn hb

#print axioms standard
#print axioms costandard
end TR31.Transfer
