module
public import SP03.ThreeNeighbor
public import SP03.PlaneTransfer

/-! Three pairwise opposite eigenvalues are impossible. All branches are integral over a diagonal datum. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge.Plane
open Matrix


namespace Pole


variable {m : ℕ} {Y G : ComplexMat m} {d : Idx m → ℂ} {i j k : Fin m}
open Pencil

theorem unique_sign {α β : ℂ} (p : Edge Y i j)
    (v : Aligned Y i α) (w : Aligned Y i β) : α=β := by
  obtain ⟨l,_,e⟩ := p.column
  have u : Y (.inl i) l≠0 := by intro t; simp [v l,t] at e
  exact mul_right_cancel₀ u ((v l).symm.trans (w l))

theorem three_null (a : AlgebraicIndependent ℚ d) (g : Direction d Y) (net : Network Y) (p : Edge Y i j) :
    Eigen Y i := by
  by_contra e
  obtain ⟨k,s,q,t⟩ := triangle a g net p
  obtain ⟨α,x,u,v⟩ := active g net p q s e
  have b : ¬Eigen Y j := fun f => not_both a g t f ⟨α,x,u⟩
  have c : ¬Eigen Y k := fun f =>
    not_both a g (t.back a g) f ⟨-α,by rw [neg_mul_neg,x],v⟩
  obtain ⟨β,_,h,l⟩ := active g net (p.back a g) t (q.ne g) b
  obtain ⟨γ,_,m',n⟩ := active g net (q.back a g) (t.back a g) (p.ne g) c
  have h₁ := unique_sign p.flip u n
  have h₂ := unique_sign q.flip v l
  have h₃ := unique_sign (p.back a g).flip h m'
  have z : α=0 := add_self_eq_zero.mp (by linear_combination h₁-h₂+h₃)
  simp [z] at x

theorem no_network (a : AlgebraicIndependent ℚ d) (g : Direction d Y) (net : Network Y) : False := by
  obtain ⟨l,u,n⟩ : ∃ l u,Y l u≠0 := by
    by_contra! e; exact g.nz (ext fun i j => e i j)
  have p := edge_of_entry n
  exact not_both a g p (three_null a g net p) (three_null a g.flip net.flip (p.back a g).flip)

variable {Y : ComplexMat 3} {d : Idx 3 → ℂ}

theorem no_direction_three (a : AlgebraicIndependent ℚ d) (g : Direction d Y) : False :=
  no_network a g (fun {_ _} e => ⟨e.ne g,Or.inl ⟨Fin.isLt _,Fin.isLt _⟩⟩)

theorem no_escape_three {f : Series.F ≃+* ℂ} {U Z : Mat 3 Series.F}
    (a : AlgebraicIndependent ℚ d)
    (h : central (f.mapMatrix U) (f.mapMatrix Z)) (b : over (diagonal d) U) : low 0 Z := by
  by_contra e
  obtain ⟨q,_,_,g,_⟩ := obstruction a h b e
  exact no_direction_three a g

open Filter Topology in
theorem compact_three (a : AlgebraicIndependent ℚ d) (r : ℕ) :
    ∃ P : Curve 3, matrixOf (spec P 0)=diagonal d ∧ AlgebraicIndependent ℚ (spec P 1) ∧
      ∃ K : Set (Coords 3), IsCompact K ∧
      ∀ᶠ t in 𝓝 (0:ℂ), AlgebraicIndependent ℚ (spec P t) →
        ∀ z : Centre (matrixOf (spec P t)) r, flat z.val∈K := by
  obtain ⟨P,h,s⟩ := line_exists (diagonal d)
  obtain ⟨f⟩ := complex_model
  refine ⟨P,h,s,curve_bound (f:=f) s ?_⟩
  intro z
  have u : f.mapMatrix (f.symm.mapMatrix z.val)=z.val :=
    Matrix.ext fun _ _ => f.apply_symm_apply _
  have k : over (diagonal d) (formal P) := h ▸ over_formal P
  exact no_escape_three a (f:=f) (by rw [u]; exact z.property.1) k

end Pole

end SP03.Series.Gauge.Plane
end
