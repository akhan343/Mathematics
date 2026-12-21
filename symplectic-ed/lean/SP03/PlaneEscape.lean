module
public import SP03.PlaneNeighbor

/-! A formal branch of rank at most two cannot have a pole with fewer than four occupied pairs. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge.Plane
open Matrix


namespace Pole
variable {m : ℕ} {f : Series.F ≃+* ℂ} {U Z V : Mat m Series.F} {p q : ℚ}

variable {Y : ComplexMat m} {d : Idx m → ℂ} {i j k : Fin m}
open Pencil

theorem support_flip (a : AlgebraicIndependent ℚ d) (g : Direction d Y) :
    supportOf Yᵀ=supportOf Y := by
  ext i
  rw [in_support,in_support]
  constructor
  · rintro ⟨b,l,e⟩
    have t : Edge Yᵀ i (halfIdx l) := ⟨b,l,rfl,e⟩
    exact (in_support _ _).mp (by simpa using (t.back a g.flip).flip.member)
  · rintro ⟨b,l,e⟩
    have t : Edge Y i (halfIdx l) := ⟨b,l,rfl,e⟩
    exact (in_support _ _).mp (t.back a g).flip.member

theorem four_of_nonnull (a : AlgebraicIndependent ℚ d) (g : Direction d Y)
    (r : Y.rank≤2) (p : Edge Y i j) (b : ¬Eigen Y i) :
    4 ≤ (supportOf Y).card := by
  obtain ⟨l,v,t⟩ : ∃ l,halfIdx l=j ∧ PairingAt Y i l l≠0 := by
    by_contra! w
    exact b (eigen_of_null a g r p w)
  obtain ⟨k,n,w⟩ := neighbor a g r (p.back a g)
  obtain ⟨s,u,q,h⟩ := w.back a g
  have ne : PairingAt Y i l u≠0 := by
    intro y
    have f := parallel a g r i l u
    have h₁ : PairingAt Y i l l*Y (.inl i) u=0 := by
      unfold PairingAt at y ⊢
      linear_combination Y (.inl i) l*y - Y (.inr i) l*f
    have h₂ : PairingAt Y i l l*Y (.inr i) u=0 := by
      unfold PairingAt at y ⊢
      linear_combination Y (.inr i) l*y + Y (.inl i) l*f
    cases s
    · exact h ((mul_eq_zero.mp h₂).resolve_left t)
    exact h ((mul_eq_zero.mp h₁).resolve_left t)
  have z : Yᵀ*Y=0 := by simpa using no_gram a g.flip (by rw [rank_transpose]; exact r) rfl
  obtain ⟨o,x,y,e⟩ := other_node z ne
  rw [v] at y
  rw [q] at e
  have ij := p.ne g
  have ki := w.ne g
  have oj := y.ne g
  have ok := e.ne g
  have c : ({o,k,i,j} : Finset (Fin m)).card=4 := by simp [oj,ok,x,ki,n,ij]
  rw [← c]
  apply Finset.card_le_card
  intro l hl
  simp only [Finset.mem_insert,Finset.mem_singleton] at hl
  rcases hl with rfl|rfl|rfl|rfl
  · exact y.member
  · exact w.member
  · exact p.member
  exact (p.back a g).member

theorem width (a : AlgebraicIndependent ℚ d) (g : Direction d Y)
    (r : Y.rank≤2) : 4 ≤ (supportOf Y).card := by
  obtain ⟨l,u,n⟩ : ∃ l u,Y l u≠0 := by
    by_contra! e; exact g.nz (ext fun i j => e i j)
  have p := edge_of_entry n
  by_cases t : Eigen Y (halfIdx l)
  · rw [← support_flip a g]
    exact four_of_nonnull a g.flip (by rw [rank_transpose]; exact r) (p.back a g).flip
      (not_both a g p t)
  exact four_of_nonnull a g r p t

theorem pole_width (a : AlgebraicIndependent ℚ d)
    (h : central (f.mapMatrix U) (f.mapMatrix Z)) (b : over (diagonal d) U)
    (r : (f.mapMatrix Z).rank≤2) (e : ¬low 0 Z) :
    ∃ q : ℚ, q < 0 ∧ low q Z ∧
      let W := Series.part q Z
      Direction d W ∧ W.rank=2 ∧ W*Wᵀ=0 ∧ Wᵀ*W=0 ∧ 4 ≤ (supportOf W).card := by
  obtain ⟨q,t,l,g,u,v,w⟩ := null_direction a h b r e
  exact ⟨q,t,l,g,u,v,w,width a g u.le⟩

theorem no_escape_small (a : AlgebraicIndependent ℚ d)
    (h : central (f.mapMatrix U) (f.mapMatrix Z)) (b : over (diagonal d) U)
    (r : (f.mapMatrix Z).rank≤2) (n : m≤3) : low 0 Z := by
  by_contra e
  obtain ⟨q,_,_,_,_,_,_,w⟩ := pole_width a h b r e
  have u := w.trans (Finset.card_le_univ _)
  rw [Fintype.card_fin] at u
  omega

end Pole

end SP03.Series.Gauge.Plane
end

