module
public import SP03.PlaneFork

/-! The skew form obtained from the columns has nonzero commutator with the symplectic matrix. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge.Plane
open Matrix


namespace Pole
variable {m : ℕ} {f : Series.F ≃+* ℂ} {U Z V : Mat m Series.F} {p q : ℚ}

variable {Y : ComplexMat m} {d : Idx m → ℂ} {i j k : Fin m}
open Pencil

theorem Edge.column (p : Edge Y i j) :
    ∃ l, halfIdx l=j ∧ (Y (.inl i) l ≠ 0 ∨ Y (.inr i) l ≠ 0) := by
  obtain ⟨b,l,w,t⟩ := p
  exact ⟨l,w,by cases b; exact Or.inr t; exact Or.inl t⟩

theorem align_pair {x y z w : ℂ} (a : x≠0 ∨ y≠0) (b : z≠0 ∨ w≠0)
    (e : x*z=y*w) (h : y*z= -(x*w)) :
    x≠0 ∧ z≠0 ∧ ∃ α : ℂ, α*α= -1 ∧ y=α*x ∧ w= -α*z := by
  have r : x≠0 := by
    intro n
    have p := a.resolve_left (not_not.mpr n)
    simp [n,p] at e h
    exact b.elim (fun t => t h) fun t => t e
  have t : z≠0 := by
    intro n
    have q := b.resolve_left (not_not.mpr n)
    simp [n,r,q] at h
  refine ⟨r,t,y/x,?_,(div_mul_cancel₀ _ r).symm,?_⟩
  · rw [div_mul_div_comm,div_eq_iff (mul_ne_zero r r)]
    apply mul_left_cancel₀ t
    linear_combination x*e+y*h
  rw [neg_mul,div_mul_eq_mul_div,← neg_div,eq_div_iff r]
  linear_combination h

theorem alignment (a : AlgebraicIndependent ℚ d) (g : Direction d Y)
    (r : Y.rank≤2) (s : Silent Y) (p : Edge Y j i) :
    ∃ α : ℂ, α*α= -1 ∧ Aligned Y i α ∧ Aligned Y j (-α) := by
  obtain ⟨l,v,b⟩ := (p.back a g).column
  obtain ⟨u,t,c⟩ := p.column
  obtain ⟨x,y⟩ := block_zero g v
  obtain ⟨z,w⟩ := block_zero g t
  obtain ⟨e,h⟩ := commute_entries (s l u) i j
  simp only [blades,of_apply,x,y,z,w,zero_mul,sub_zero] at e h
  obtain ⟨n,m,α,k,f,o⟩ := align_pair b c e h
  refine ⟨α,k,fun q => ?_,fun q => ?_⟩
  · apply mul_left_cancel₀ n
    linear_combination (parallel a g r i l q) + Y (.inl i) q*f
  · apply mul_left_cancel₀ m
    linear_combination (parallel a g r j u q) + Y (.inl j) q*o

theorem not_silent (a : AlgebraicIndependent ℚ d) (g : Direction d Y)
    (r : Y.rank≤2) : ¬Silent Y := by
  intro s
  obtain ⟨l,u,n⟩ : ∃ l u,Y l u≠0 := by
    by_contra! e; exact g.nz (ext fun i j => e i j)
  have p := edge_of_entry n
  obtain ⟨k,w,b⟩ := neighbor a g r p
  obtain ⟨α,v,h,t⟩ := alignment a g r s p
  obtain ⟨β,z,j,c⟩ := alignment a g r s b
  have e : α=β := by
    obtain ⟨i,_,n⟩ := (p.back a g).column
    have f : Y (.inl (halfIdx u)) i≠0 := by
      intro m; simp [h i,m] at n
    exact mul_right_cancel₀ f ((h i).symm.trans (j i))
  subst β
  exact fork a g r p b w.symm v h t c

end Pole

end SP03.Series.Gauge.Plane
end

