module
public import TR31.OrbitSecond
public import TR31.TransferSingle

/-! # Returning from the two children of the first cut to the actual secant rank -/
@[expose] public section
noncomputable section
namespace TR31.Orbit
open Module exteriorPower
open Transfer (V inside front inc e forget star faces Three tangent)
variable {α : Type} {p n r s A B h : ℕ}

theorem tangent_to_secRank [Fintype α] (hs : Fintype.card α = s)
    (x : α → Fin p → V n) :
    finrank ℂ ↥(⨆ i, wedgeTangent ℂ (x i)) ≤ secRank p n s := by
  let e : Fin s ≃ α := Fintype.equivOfCardEq (by rw [Fintype.card_fin,hs])
  let u : Param p n s → ℂ := fun (i,b,j) => x (e i) j b
  have h := rank_jacobianAt_le (pluckerSum p n s) u
  rw [jacobianAt_pluckerSum,tangentMatrix_rank] at h
  have he : (⨆ i, wedgeTangent ℂ (frame u i)) = (⨆ i, wedgeTangent ℂ (x i)) :=
    e.iSup_congr (fun _ => rfl)
  rw [he] at h
  exact h

theorem ungroup_triples (x y : Fin p → V n) (z : Three p n)
    (hs : A+B+3*h=s)
    (hg : Good (three A B h (wedgeTangent ℂ x) (wedgeTangent ℂ y) (tangent z)) r) :
    r ≤ secRank p n s := by
  obtain ⟨g,hg⟩ := hg
  let I := Fin A ⊕ Fin B ⊕ Fin h × Fin 3
  let u : I → Fin p → V n := Sum.elim
    (fun i => (g (.inl i)) ∘ x)
    (Sum.elim (fun j => (g (.inr (.inl j))) ∘ y)
      (fun k => (g (.inr (.inr k.1))) ∘ z k.2))
  have hc : Fintype.card I = s := by
    simp [I]
    omega
  refine hg.trans ((Submodule.finrank_mono ?_).trans (tangent_to_secRank hc u))
  apply iSup_le
  rintro (i|j|k)
  · rw [three,Sum.elim_inl,Transfer.move_tangent]
    exact le_iSup_of_le (.inl i) le_rfl
  · rw [three,Sum.elim_inr,Sum.elim_inl,Transfer.move_tangent]
    exact le_iSup_of_le (.inr (.inl j)) le_rfl
  · rw [three,Sum.elim_inr,Sum.elim_inr,move,tangent,Submodule.map_iSup]
    apply iSup_le
    intro l
    exact le_iSup_of_le (.inr (.inr (k,l))) (Transfer.move_tangent _ _).le

lemma Good.swap {X Y Z : Space p n} (hg : Good (three B A h Y X Z) r) :
    Good (three A B h X Y Z) r := by
  obtain ⟨g,hg⟩ := hg
  let g' : Fin A ⊕ Fin B ⊕ Fin h → Auto n := Sum.elim
    (fun i => g (.inr (.inl i))) (Sum.elim (fun j => g (.inl j))
      (fun k => g (.inr (.inr k))))
  refine ⟨g',hg.trans (Submodule.finrank_mono (iSup_le ?_))⟩
  rintro (i|j|k)
  · exact le_iSup_of_le (.inr (.inl i)) le_rfl
  · exact le_iSup_of_le (.inl j) le_rfl
  · exact le_iSup_of_le (.inr (.inr k)) le_rfl

/-- Ordinary groups split in both directions. Triples use the first projection
and second kernel only, so no purity hypothesis is required here. -/
theorem first {l m : ℕ} (x : Fin (p+1) → V n) (y : Fin p → V n)
    (z : Three (p+1) (n+1)) {X : Space (p+1) n} {Y : Space p n}
    (hX : X ≤ (tangent z).map (forget (p+1) n)) (hY : Y.map (front p n) ≤ tangent z)
    (hx : Good (three A B h (wedgeTangent ℂ x) (Transfer.star y) X) l)
    (hy : Good (three B A h (wedgeTangent ℂ y) (faces x) Y) m)
    (hs : A+B+3*h=s) : l+m ≤ secRank (p+1) (n+1) s := by
  apply ungroup_triples (inc n ∘ x) (Fin.cons (e n) (inc n ∘ y)) z hs
  apply cut _ _ hx hy.swap
  · rintro (i|j|k)
    · exact Transfer.projected_of_inside (Transfer.map_tangent x)
    · exact Transfer.projected_of_inside (le_sup_left.trans (Transfer.tangent_through y))
    · exact hX
  · rintro (i|j|k)
    · exact le_sup_right.trans (Transfer.tangent_avoids x)
    · exact Transfer.front_tangent y
    · exact hY

#print axioms first
end TR31.Orbit
