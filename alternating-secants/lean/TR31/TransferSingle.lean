module
public import TR31.TransferBasic

/-! The elementary hyperplane cuts of the tangent, star, and face spaces. -/

@[expose] public section
noncomputable section
namespace TR31.Transfer
open Module exteriorPower Orbit
variable {p n b : ℕ}

def upFrame (u : Fin p → V n) : Fin (p+1) → V (n+1) := Fin.cons (e n) (inc n ∘ u)

theorem upFrame_li {u : Fin p → V n} (h : LinearIndependent ℂ u) :
    LinearIndependent ℂ (upFrame u) := independent_cons h one_ne_zero

theorem swap_first (a b : V n) (u : Fin p → V n) :
    ιMulti ℂ (p+2) (Fin.cons a (Fin.cons b u)) =
      -ιMulti ℂ (p+2) (Fin.cons b (Fin.cons a u)) := by
  let z : Fin (p+2) → V n := Fin.cons b (Fin.cons a u)
  have he : Fin.cons a (Fin.cons b u) = z ∘ Equiv.swap 0 (Fin.succ 0) := by
    funext j
    cases j using Fin.cases with
    | zero => simp [z]
    | succ j =>
      cases j using Fin.cases with
      | zero => simp [z]
      | succ i =>
        rw [Function.comp_apply,Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _)
          (fun h => Fin.succ_ne_zero i (Fin.succ_injective _ h))]
        rfl
  rw [he,AlternatingMap.map_swap _ _ (Fin.succ_ne_zero _).symm]

theorem cons_map (x : V n) (s : Fin p → V n) :
    inc n ∘ Fin.cons x s = Fin.cons (inc n x) (inc n ∘ s) := by
  funext j
  cases j using Fin.cases <;> rfl

theorem tangent_avoids (u : Fin (p+1) → V n) :
    (wedgeTangent ℂ u).map (inside (p+1) n) ⊔ (faces u).map (front p n) ≤
      wedgeTangent ℂ (inc n ∘ u) := by
  refine sup_le (map_tangent u) ?_
  apply Submodule.map_le_iff_le_comap.mpr
  apply Submodule.span_le.mpr
  rintro _ ⟨l,rfl⟩
  apply Submodule.mem_comap.mpr
  rw [front_apply]
  apply mem_wedgeTangent_of_almost _ _ 0
  intro j hj
  obtain ⟨a,rfl⟩ := Fin.exists_succ_eq_of_ne_zero hj
  exact Submodule.subset_span ⟨l.succAbove a,rfl⟩

theorem tangent_through (u : Fin p → V n) :
    (star u).map (inside (p+1) n) ⊔ (wedgeTangent ℂ u).map (front p n) ≤
      wedgeTangent ℂ (upFrame u) := by
  refine sup_le ?_ (front_tangent u)
  apply Submodule.map_le_iff_le_comap.mpr
  apply Submodule.span_le.mpr
  rintro _ ⟨w,rfl⟩
  apply Submodule.mem_comap.mpr
  rw [inside_apply]
  apply Submodule.subset_span
  refine ⟨(0,inc n w),?_⟩
  apply congrArg (ιMulti ℂ (p+1))
  funext j
  cases j using Fin.cases <;> simp [upFrame]

theorem star_avoids (u : Fin p → V n) :
    (star u).map (inside (p+1) n) ⊔ (Submodule.span ℂ {ιMulti ℂ p u}).map (front p n) ≤
      star (inc n ∘ u) := by
  apply sup_le
  · apply Submodule.map_le_iff_le_comap.mpr
    apply Submodule.span_le.mpr
    rintro _ ⟨w,rfl⟩
    apply Submodule.mem_comap.mpr
    rw [inside_apply,cons_map]
    exact Submodule.subset_span ⟨inc n w,rfl⟩
  · rw [Submodule.map_span,Set.image_singleton,Submodule.span_singleton_le_iff_mem,front_apply]
    exact Submodule.subset_span ⟨e n,rfl⟩

theorem star_through (u : Fin p → V n) :
    (star u).map (front (p+1) n) ≤ star (upFrame u) := by
  apply Submodule.map_le_iff_le_comap.mpr
  apply Submodule.span_le.mpr
  rintro _ ⟨w,rfl⟩
  apply Submodule.mem_comap.mpr
  rw [front_apply,cons_map,swap_first]
  exact Submodule.neg_mem _ (Submodule.subset_span ⟨inc n w,rfl⟩)

theorem faces_avoids (u : Fin (p+1) → V n) :
    (faces u).map (inside p n) ≤ faces (inc n ∘ u) := by
  apply Submodule.map_le_iff_le_comap.mpr
  apply Submodule.span_le.mpr
  rintro _ ⟨l,rfl⟩
  apply Submodule.mem_comap.mpr
  rw [inside_apply]
  exact Submodule.subset_span ⟨l,rfl⟩

theorem faces_through (u : Fin (p+1) → V n) :
    (Submodule.span ℂ {ιMulti ℂ (p+1) u}).map (inside (p+1) n) ⊔
      (faces u).map (front p n) ≤ faces (upFrame u) := by
  apply sup_le
  · rw [Submodule.map_span,Set.image_singleton,Submodule.span_singleton_le_iff_mem,inside_apply]
    exact Submodule.subset_span ⟨0,rfl⟩
  · apply Submodule.map_le_iff_le_comap.mpr
    apply Submodule.span_le.mpr
    rintro _ ⟨l,rfl⟩
    apply Submodule.mem_comap.mpr
    rw [front_apply]
    apply Submodule.subset_span
    refine ⟨l.succ,?_⟩
    dsimp only
    rw [upFrame,Fin.cons_comp_succ_succAbove]
    rfl

theorem ordinary_avoids {s : Fin (p+1) → V (n+1)} (hs : LinearIndependent ℂ s)
    (hn : n=p+b) (hb : 1 ≤ b) :
    ∃ g, Pure (move g (wedgeTangent ℂ s)) ((p+1)*(b-1)+1) (p+1) := by
  obtain ⟨u,hu⟩ := independent_frame (show p+1 ≤ n by omega)
  obtain ⟨g,hg⟩ := frame_equiv hs (independent_inc hu)
  refine ⟨g,?_⟩
  rw [move_tangent,hg]
  refine ⟨_,_,le_sup_left.trans (tangent_avoids u),le_sup_right.trans (tangent_avoids u),
    ?_,faces_rank hu⟩
  rw [wedgeTangent_finrank (by omega) hu,show finrank ℂ (V n) = n by simp [V],show n-(p+1)=b-1 by omega]

theorem ordinary_through {s : Fin (p+1) → V (n+1)} (hs : LinearIndependent ℂ s)
    (hn : n=p+b) (hp : 1 ≤ p) :
    ∃ g, Pure (move g (wedgeTangent ℂ s)) b (p*b+1) := by
  obtain ⟨u,hu⟩ := independent_frame (show p ≤ n by omega)
  obtain ⟨g,hg⟩ := frame_equiv hs (upFrame_li hu)
  refine ⟨g,?_⟩
  rw [move_tangent,hg]
  refine ⟨_,_,le_sup_left.trans (tangent_through u),le_sup_right.trans (tangent_through u),
    (star_rank hu).trans (by omega),?_⟩
  rw [wedgeTangent_finrank hp hu,show finrank ℂ (V n) = n by simp [V],show n-p=b by omega]

theorem star_free {s : Fin p → V (n+1)} (hs : LinearIndependent ℂ s) (hn : n=p+b) :
    ∃ g, Pure (move g (star s)) b 1 := by
  obtain ⟨u,hu⟩ := independent_frame (show p ≤ n by omega)
  obtain ⟨g,hg⟩ := frame_equiv hs (independent_inc hu)
  refine ⟨g,?_⟩
  rw [move_star,hg]
  exact ⟨_,_,le_sup_left.trans (star_avoids u),le_sup_right.trans (star_avoids u),
    (star_rank hu).trans (by omega),finrank_span_singleton (simple_ne hu)⟩

theorem star_whole {s : Fin p → V (n+1)} (hs : LinearIndependent ℂ s)
    (hn : n=p+b) (hp : 1 ≤ p) :
    ∃ g, Pure (move g (star s)) 0 (b+1) := by
  cases p with
  | zero => omega
  | succ p =>
    obtain ⟨u,hu⟩ := independent_frame (show p ≤ n by omega)
    obtain ⟨g,hg⟩ := frame_equiv hs (upFrame_li hu)
    refine ⟨g,?_⟩
    rw [move_star,hg]
    exact ⟨⊥,_,by simp,star_through u,by simp,(star_rank hu).trans (by omega)⟩

theorem faces_free {s : Fin (p+2) → V (n+1)} (hs : LinearIndependent ℂ s) (hn : n=p+b)
    (hb : 1 ≤ b) : ∃ g, Pure (move g (faces s)) 1 (p+1) := by
  obtain ⟨u,hu⟩ := independent_frame (show p+1 ≤ n by omega)
  obtain ⟨g,hg⟩ := frame_equiv hs (upFrame_li hu)
  refine ⟨g,?_⟩
  rw [move_faces,hg]
  exact ⟨_,_,le_sup_left.trans (faces_through u),le_sup_right.trans (faces_through u),
    finrank_span_singleton (simple_ne hu),faces_rank hu⟩

theorem faces_whole {s : Fin (p+2) → V (n+1)} (hs : LinearIndependent ℂ s) (hn : n=p+b)
    (hb : 2 ≤ b) : ∃ g, Pure (move g (faces s)) (p+2) 0 := by
  obtain ⟨u,hu⟩ := independent_frame (show p+2 ≤ n by omega)
  obtain ⟨g,hg⟩ := frame_equiv hs (independent_inc hu)
  refine ⟨g,?_⟩
  rw [move_faces,hg]
  exact ⟨_,⊥,faces_avoids u,by simp,faces_rank hu,by simp⟩

end TR31.Transfer
