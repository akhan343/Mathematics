module
public import SP03.PlaneNode

/-! Each vertex of the leading support has at least two distinct neighbors. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge.Plane
open Matrix


namespace Pole
variable {m : ℕ} {f : Series.F ≃+* ℂ} {U Z V : Mat m Series.F} {p q : ℚ}

variable {Y : ComplexMat m} {d : Idx m → ℂ} {i j k : Fin m}
open Pencil

theorem not_both (a : AlgebraicIndependent ℚ d) (g : Direction d Y)
    (e : Edge Y i j) (s : Eigen Y i) (t : Eigen Yᵀ i) : False := by
  obtain ⟨α,ha,x⟩ := s
  obtain ⟨β,hb,y⟩ := t
  simp only [transpose_apply] at y
  have n := e.ne g
  obtain ⟨δ,h⟩ := independent_free a (fun k => if k=.inl i then 1 else 0)
  have k := relation g.right (.inl i) (.inl j)
  have l := relation g.right (.inl i) (.inr j)
  have u := relation g.left (.inl i) (.inl j)
  have v := relation g.left (.inl i) (.inr j)
  simp only [sign,Sum.elim_inl,Sum.elim_inr,Sum.swap_inl,Sum.swap_inr,transpose_apply,
    one_mul,neg_mul,x,y] at k l u v
  obtain ⟨r,w,_,_⟩ := impossible_edge (a:=d (.inl i)) (b:=d (.inr i))
    (c:=d (.inl j)) (d:=d (.inr j)) δ (by simp [h]) (by simp [h])
    (by simp [h,n.symm]) (by simp [h]) ha hb k l u v
  obtain ⟨b,m,rfl,p⟩ := e
  cases m <;> cases b <;> simp [signIndex,halfIdx] at r w p <;>
    simp [x,r,w] at p

theorem sum_pair (z : Yᵀ*Y=0) (l u : Idx m) : ∑ i, PairingAt Y i l u=0 := by
  have h := congrArg (fun G : ComplexMat m => G l u) z
  simpa [PairingAt,Matrix.mul_apply,Fintype.sum_sum_type,Finset.sum_add_distrib] using h

theorem other_node (z : Yᵀ*Y=0) {l u : Idx m} (n : PairingAt Y i l u≠0) :
    ∃ k, k≠i ∧ Edge Y k (halfIdx l) ∧ Edge Y k (halfIdx u) := by
  by_contra! b
  apply n
  have t := sum_pair z l u
  rw [Finset.sum_eq_single i _ (by simp)] at t
  · exact t
  intro k _ w
  by_cases c : Edge Y k (halfIdx l)
  · have v := b k w c
    have h (x : Bool) : Y (signIndex k x) u=0 := by_contra fun y => v ⟨x,u,rfl,y⟩
    rw [PairingAt,show Y (.inl k) u=0 from h true,show Y (.inr k) u=0 from h false]
    simp
  have h (x : Bool) : Y (signIndex k x) l=0 := by_contra fun y => c ⟨x,l,rfl,y⟩
  rw [PairingAt,show Y (.inl k) l=0 from h true,show Y (.inr k) l=0 from h false]
  simp

theorem neighbor (a : AlgebraicIndependent ℚ d) (g : Direction d Y)
    (r : Y.rank≤2) (p : Edge Y i j) : ∃ k, k≠i ∧ Edge Y k j := by
  by_contra! b
  apply not_both a g p
  · apply eigen_of_null a g r p
    intro l hl
    by_contra v
    obtain ⟨k,t,w,_⟩ := other_node
      (Y:=Y) (by simpa using no_gram a g.flip (by rw [rank_transpose]; exact r) rfl) v
    rw [hl] at w
    exact b _ t w
  · apply eigen_of_null a g.flip (by rw [rank_transpose]; exact r) (p.back a g).flip
    intro l hl
    by_contra v
    obtain ⟨k,t,w,_⟩ := other_node (Y:=Yᵀ) (by simpa using no_gram a g r rfl) v
    rw [hl] at w
    have y : Edge Y j k := by simpa using w.flip
    exact b _ t (y.back a g)

end Pole

end SP03.Series.Gauge.Plane
end

