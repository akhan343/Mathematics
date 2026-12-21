module
public import SP03.PlaneEdge
public import SP03.PlanePieces

/-! An occupied row pair determines a single projective direction, shared by all nonzero columns. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge.Plane
open Matrix


namespace Pole
variable {m : ℕ} {f : Series.F ≃+* ℂ} {U Z V : Mat m Series.F} {p q : ℚ}

variable {Y : ComplexMat m} {d : Idx m → ℂ} {i j k : Fin m}
open Pencil

def Edge (Y : ComplexMat m) (i j : Fin m) :=
  ∃ b l, halfIdx l = j ∧ Y (signIndex i b) l≠0
def PairingAt (Y : ComplexMat m) (i : Fin m) (l u : Idx m) :=
  Y (.inl i) l * Y (.inl i) u + Y (.inr i) l * Y (.inr i) u
def Eigen (Y : ComplexMat m) (i : Fin m) :=
  ∃ α : ℂ, α*α= -1 ∧ ∀ l, Y (.inr i) l=α*Y (.inl i) l

theorem edge_of_entry {l u : Idx m} (t : Y l u≠0) : Edge Y (halfIdx l) (halfIdx u) := by
  cases l with
  | inl l => exact ⟨true,u,rfl,t⟩
  | inr l => exact ⟨false,u,rfl,t⟩

theorem Edge.flip (p : Edge Y i j) : Edge Yᵀ j i := by
  obtain ⟨b,l,rfl,t⟩ := p
  have e := edge_of_entry (Y:=Yᵀ) (l:=l) (u:=signIndex i b) t
  cases b <;> exact e

theorem Edge.ne (p : Edge Y i j) (g : Direction d Y) : i≠j := by
  obtain ⟨b,l,rfl,t⟩ := p
  rintro rfl
  cases l <;> cases b <;> first | exact t (g.diag _) | exact t (g.mate _)

theorem Edge.member (p : Edge Y i j) : i ∈ supportOf Y := by
  obtain ⟨b,l,_,t⟩ := p
  exact (in_support _ _).mpr ⟨b,l,t⟩

theorem Edge.back (p : Edge Y i j) (a : AlgebraicIndependent ℚ d) (g : Direction d Y) :
    Edge Y j i := by
  obtain ⟨b,l,rfl,t⟩ := p
  rcases reverse_hit a g.right g.left t with e|e
  · cases b <;> exact edge_of_entry e
  · cases b <;> cases l <;> exact edge_of_entry e

theorem parallel (a : AlgebraicIndependent ℚ d) (g : Direction d Y) (r : Y.rank≤2)
    (i : Fin m) (l u : Idx m) :
    Y (.inl i) l * Y (.inr i) u=Y (.inl i) u * Y (.inr i) l := by
  by_cases t : ∃ j, Edge Y i j
  · obtain ⟨j,s⟩ := t
    obtain ⟨b,k,h,w⟩ := s.back a g
    obtain ⟨x,y⟩ : Y (.inl i) k=0 ∧ Y (.inr i) k=0 := by
      subst i
      cases k
      · exact ⟨g.diag _,g.mate _⟩
      · exact ⟨g.mate _,g.diag _⟩
    let P := Y.submatrix ![Sum.inl i,Sum.inr i,signIndex j b] ![l,u,k]
    have z : P.det=0 := by
      by_contra nz
      have h : P.rank ≤ 2 := (rank_submatrix_le _ _ _).trans r
      rw [rank_of_det_ne_zero nz,Fintype.card_fin] at h
      exact (by decide : ¬3≤2) h
    rw [det_fin_three] at z
    change Y (.inl i) l * Y (.inr i) u * Y (signIndex j b) k -
        Y (.inl i) l * Y (.inr i) k * Y (signIndex j b) u -
        Y (.inl i) u * Y (.inr i) l * Y (signIndex j b) k +
        Y (.inl i) u * Y (.inr i) k * Y (signIndex j b) l +
        Y (.inl i) k * Y (.inr i) l * Y (signIndex j b) u -
        Y (.inl i) k * Y (.inr i) u * Y (signIndex j b) l = 0 at z
    simp only [x,y,mul_zero,zero_mul,sub_zero,add_zero] at z
    exact mul_right_cancel₀ w (sub_eq_zero.mp z)
  · have v (j : Idx m) : Y (.inl i) j=0 :=
      by_contra fun n => t ⟨_,edge_of_entry (l:=.inl i) n⟩
    rw [v,v,zero_mul,zero_mul]

theorem eigen_of_null (a : AlgebraicIndependent ℚ d) (g : Direction d Y)
    (r : Y.rank≤2) (e : Edge Y i j) (z : ∀ l, halfIdx l=j → PairingAt Y i l l=0) :
    Eigen Y i := by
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
  exact (parallel a g r i l k).trans (mul_comm _ _)

end Pole

end SP03.Series.Gauge.Plane
end

