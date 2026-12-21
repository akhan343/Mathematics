module
public import SP03.ThreeGram

/-! Every edge of an alleged pole belongs to a triangle. A non-null vertex forces a nonzero Gram block between its neighbors. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge.Plane
open Matrix


namespace Pole


variable {m : ℕ} {Y G : ComplexMat m} {d : Idx m → ℂ} {i j k : Fin m}
open Pencil

theorem three_eigen (g : Direction d Y) (net : Network Y) (e : Edge Y i j)
    (z : ∀ l, halfIdx l=j → PairingAt Y i l l=0) : Eigen Y i := by
  obtain ⟨b,l,rfl,n⟩ := e
  have t := z l rfl
  unfold PairingAt at t
  have u : Y (.inl i) l≠0 := by
    intro q
    have w : Y (.inr i) l=0 := by simpa [q] using t
    cases b <;> contradiction
  refine ⟨Y (.inr i) l / Y (.inl i) l,?_,?_⟩
  · rw [div_mul_div_comm,div_eq_iff (mul_ne_zero u u)]
    linear_combination t
  intro k
  rw [div_mul_eq_mul_div,eq_div_iff u,mul_comm]
  exact (three_parallel g net i l k).trans (mul_comm _ _)

theorem gram_sum (Y : ComplexMat m) (l u : Idx m) :
    ∑ i, PairingAt Y i l u=(Yᵀ*Y) l u := by
  simp [PairingAt,Matrix.mul_apply,Fintype.sum_sum_type,Finset.sum_add_distrib]

theorem three_leaf (g : Direction d Y) (net : Network Y) (e : Edge Y i j)
    (b : ∀ k, k≠i → ¬Edge Y k j) : Eigen Y i := by
  apply three_eigen g net e
  intro l hl
  have t := gram_sum Y l l
  rw [gram_diag g.flip net.flip (G:=Yᵀ*Y) (by rw [transpose_transpose]) l,Finset.sum_eq_single i _ (by simp)] at t
  · exact t
  intro k _ w
  have h (x : Bool) : Y (signIndex k x) l=0 := by_contra fun y => b k w ⟨x,l,hl,y⟩
  simp [PairingAt,show Y (.inl k) l=0 from h true,show Y (.inr k) l=0 from h false]

theorem three_neighbor (a : AlgebraicIndependent ℚ d) (g : Direction d Y) (net : Network Y)
    (p : Edge Y i j) : ∃ k, k≠i ∧ Edge Y k j := by
  by_contra! b
  apply not_both a g p (three_leaf g net p b)
  apply three_leaf g.flip net.flip (p.back a g).flip
  intro k t h
  have w : Edge Y j k := by simpa using h.flip
  exact b k t (w.back a g)

theorem early_edge (a : AlgebraicIndependent ℚ d) (g : Direction d Y) (net : Network Y)
    (p : Edge Y i j) : j.val<3 := by
  obtain ⟨k,t,v⟩ := three_neighbor a g net p
  have u := net p
  have w := net v
  unfold Allowed at *
  omega

theorem triangle (a : AlgebraicIndependent ℚ d) (g : Direction d Y) (net : Network Y) (p : Edge Y i j) :
    ∃ k, j≠k ∧ Edge Y i k ∧ Edge Y j k := by
  obtain ⟨k,t,v⟩ := three_neighbor a g net p
  obtain ⟨l,s,w⟩ := three_neighbor a g net (p.back a g)
  have e : l=k := by
    have h₁ := early_edge a g net p
    have h₂ := early_edge a g net (p.back a g)
    have h₃ := early_edge a g net (v.back a g)
    have h₄ := early_edge a g net (w.back a g)
    have x := v.ne g
    have y := w.ne g
    have z := p.ne g
    omega
  subst l
  exact ⟨k,(v.ne g).symm,w.back a g,v.back a g⟩

theorem active (g : Direction d Y) (net : Network Y) (p : Edge Y i j) (q : Edge Y i k) (s : j≠k)
    (b : ¬Eigen Y i) : ∃ α : ℂ, α*α= -1 ∧ Aligned Yᵀ j α ∧ Aligned Yᵀ k (-α) := by
  obtain ⟨l,v,t⟩ : ∃ l,halfIdx l=j ∧ PairingAt Y i l l≠0 := by
    by_contra! w
    exact b (three_eigen g net p w)
  obtain ⟨x,u,r,h⟩ := q
  have ne : PairingAt Y i l u≠0 := by
    intro y
    have f := three_parallel g net i l u
    have h₁ : PairingAt Y i l l*Y (.inl i) u=0 := by
      unfold PairingAt at y ⊢
      linear_combination Y (.inl i) l*y - Y (.inr i) l*f
    have h₂ : PairingAt Y i l l*Y (.inr i) u=0 := by
      unfold PairingAt at y ⊢
      linear_combination Y (.inr i) l*y + Y (.inl i) l*f
    cases x
    · exact h ((mul_eq_zero.mp h₂).resolve_left t)
    exact h ((mul_eq_zero.mp h₁).resolve_left t)
  apply gram_alignment g.flip net.flip (G:=Yᵀ*Y) (by rw [transpose_transpose])
  rw [← v,← r]
  apply edge_of_entry (l:=l) (u:=u)
  rw [← gram_sum,Finset.sum_eq_single i _ (by simp)]
  · exact ne
  intro n _ w
  by_cases c : Allowed n j
  swap
  · obtain ⟨f,o⟩ := away net (l:=l) (i:=n) (by rwa [v])
    simp [PairingAt,f,o]
  by_cases z : Allowed n k
  swap
  · obtain ⟨f,o⟩ := away net (l:=u) (i:=n) (by rwa [r])
    simp [PairingAt,f,o]
  exact False.elim (w (only_third (net p) (net ⟨x,u,r,h⟩) s c z))

end Pole

end SP03.Series.Gauge.Plane
end
