module
public import TR31.TransferJoin
public import TR31.Orbit
import TauCeti.LinearAlgebra.ExteriorPower.Basic
import TauCeti.LinearAlgebra.Basis.SumExtend

/-! Frame changes of basis, spaces obtained by adding a vector and spaces
obtained by omitting one. -/

@[expose] public section
noncomputable section
namespace TR31.Transfer
open Module exteriorPower Orbit
variable {p n : ℕ}

def star (s : Fin p → V n) : Space (p+1) n :=
  Submodule.span ℂ (Set.range fun y : V n => ιMulti ℂ (p+1) (Fin.cons y s))

def faces (s : Fin (p+1) → V n) : Space p n :=
  Submodule.span ℂ (Set.range fun l : Fin (p+1) => ιMulti ℂ p (s ∘ l.succAbove))

theorem frame_equiv {u v : Fin p → V n} (hu : LinearIndependent ℂ u)
    (hv : LinearIndependent ℂ v) : ∃ g : Auto n, g ∘ u = v := by
  let f := (Basis.span hu).equiv (Basis.span hv) (Equiv.refl _)
  obtain ⟨g,hg⟩ := Submodule.exists_linearEquiv_restrict_eq f
  refine ⟨g,?_⟩
  funext i
  have he := hg ((Basis.span hu) i)
  rw [show f ((Basis.span hu) i) = (Basis.span hv) i from Basis.equiv_apply _ _ _ _] at he
  simpa using he.symm

theorem move_tangent (g : Auto n) (u : Fin p → V n) :
    move g (wedgeTangent ℂ u) = wedgeTangent ℂ (g ∘ u) := by
  have aux (g : Auto n) (u : Fin p → V n) :
      move g (wedgeTangent ℂ u) ≤ wedgeTangent ℂ (g ∘ u) := by
    unfold move
    apply Submodule.map_le_iff_le_comap.mpr
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨l,y⟩,rfl⟩
    apply Submodule.mem_comap.mpr
    rw [map_apply_ιMulti]
    apply Submodule.subset_span
    refine ⟨(l,g y),?_⟩
    apply congrArg (ιMulti ℂ p)
    funext j
    by_cases h : j = l <;> simp [h]
  refine le_antisymm (aux _ _) ?_
  have h : move g.symm (wedgeTangent ℂ (g ∘ u)) ≤ wedgeTangent ℂ u := by
    simpa [Function.comp_def] using aux g.symm (g ∘ u)
  have he : move g (move g.symm (wedgeTangent ℂ (g ∘ u))) ≤ move g (wedgeTangent ℂ u) :=
    Submodule.map_mono h
  simpa [move_trans] using he

theorem move_star (g : Auto n) (u : Fin p → V n) :
    move g (star u) = star (g ∘ u) := by
  have aux (g : Auto n) (u : Fin p → V n) : move g (star u) ≤ star (g ∘ u) := by
    unfold move
    apply Submodule.map_le_iff_le_comap.mpr
    apply Submodule.span_le.mpr
    rintro _ ⟨y,rfl⟩
    apply Submodule.mem_comap.mpr
    rw [map_apply_ιMulti]
    apply Submodule.subset_span
    refine ⟨g y,?_⟩
    apply congrArg (ιMulti ℂ (p+1))
    funext j
    cases j using Fin.cases <;> rfl
  refine le_antisymm (aux _ _) ?_
  have h : move g.symm (star (g ∘ u)) ≤ star u := by
    simpa [Function.comp_def] using aux g.symm (g ∘ u)
  have he : move g (move g.symm (star (g ∘ u))) ≤ move g (star u) :=
    Submodule.map_mono h
  simpa [move_trans] using he

theorem move_faces (g : Auto n) (u : Fin (p+1) → V n) :
    move g (faces u) = faces (g ∘ u) := by
  unfold move faces
  rw [Submodule.map_span,← Set.range_comp]
  simp only [Function.comp_def,map_apply_ιMulti]
  rfl

theorem simple_ne {u : Fin p → V n} (hu : LinearIndependent ℂ u) : ιMulti ℂ p u ≠ 0 :=
  (ιMulti_ne_zero_iff _).mpr hu

theorem star_rank {s : Fin p → V n} (hs : LinearIndependent ℂ s) :
    finrank ℂ (star s) = n-p := by
  let f := (prepend p n).flip (ιMulti ℂ p s)
  have hf (a) : f a = ιMulti ℂ (p+1) (Fin.cons a s) := prepend_apply a s
  have hk : LinearMap.ker f = Submodule.span ℂ (Set.range s) := by
    ext a
    rw [LinearMap.mem_ker,hf]
    apply not_iff_not.mp
    change ιMulti ℂ (p+1) (Fin.cons a s) ≠ 0 ↔ _
    rw [ιMulti_ne_zero_iff,linearIndependent_finCons,and_iff_right hs]
  have hr : star s = LinearMap.range f := by
    unfold star
    simp_rw [← hf]
    exact Submodule.span_eq (LinearMap.range f)
  have h := LinearMap.finrank_range_add_finrank_ker f
  rw [← hr,hk,finrank_span_eq_card hs,Fintype.card_fin] at h
  rw [show finrank ℂ (V n) = n by simp [V]] at h
  omega

theorem faces_rank {s : Fin (p+1) → V n} (hs : LinearIndependent ℂ s) :
    finrank ℂ (faces s) = p+1 := by
  let b := Basis.sumExtend hs
  let f := fun l : Fin (p+1) => alternatingMapToDual ℂ (V n) p
    (fun j => b.coord (.inl (l.succAbove j)))
  have h : LinearIndependent ℂ (fun l : Fin (p+1) => ιMulti ℂ p (s ∘ l.succAbove)) := by
    apply LinearIndependent.of_pairwise_dual_eq_zero_one _ f
    · intro l k hlk
      obtain ⟨a,ha⟩ := Fin.exists_succAbove_eq (Ne.symm hlk)
      unfold f
      rw [alternatingMapToDual_apply_ιMulti]
      apply Matrix.det_eq_zero_of_column_eq_zero a
      intro i
      simp only [Matrix.of_apply,Function.comp_apply,ha]
      rw [← Basis.sumExtend_apply_inl hs (k.succAbove i)]
      simp [b,Basis.coord_apply,Fin.ne_succAbove,-Basis.sumExtend_apply_inl]
    · intro l
      unfold f
      rw [alternatingMapToDual_apply_ιMulti,← Matrix.det_one (n := Fin p)]
      congr 1
      ext i j
      simp only [Matrix.of_apply,Function.comp_apply]
      rw [← Basis.sumExtend_apply_inl hs (l.succAbove i)]
      simp [b,Basis.coord_apply,Finsupp.single_apply,Matrix.one_apply,-Basis.sumExtend_apply_inl]
  exact (finrank_span_eq_card h).trans (Fintype.card_fin _)

theorem independent_frame (hp : p ≤ n) : ∃ s : Fin p → V n, LinearIndependent ℂ s :=
  ⟨_, (Pi.basisFun ℂ (Fin n)).linearIndependent.comp _ (Fin.castLE_injective hp)⟩

theorem independent_inc {s : Fin p → V n} (hs : LinearIndependent ℂ s) :
    LinearIndependent ℂ (inc n ∘ s) := hs.map' _ (LinearMap.ker_eq_bot.mpr inc_inj)

theorem independent_cons {s : Fin p → V n} (hs : LinearIndependent ℂ s)
    {a : V (n+1)} (ha : a 0 ≠ 0) : LinearIndependent ℂ (Fin.cons a (inc n ∘ s)) := by
  apply (independent_inc hs).finCons
  have hz : Submodule.span ℂ (Set.range (inc n ∘ s)) ≤
      LinearMap.ker (LinearMap.proj (0 : Fin (n+1)) : V (n+1) →ₗ[ℂ] ℂ) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact LinearMap.mem_ker.mpr rfl
  exact fun h => ha (LinearMap.mem_ker.mp (hz h))

#print axioms star_rank
#print axioms faces_rank
end TR31.Transfer
