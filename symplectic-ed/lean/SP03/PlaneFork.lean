module
public import SP03.PlaneOpposite

/-! A pair and two of its neighbors cannot have opposite alignments. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge.Plane
open Matrix


namespace Pole
variable {m : ℕ} {f : Series.F ≃+* ℂ} {U Z V : Mat m Series.F} {p q : ℚ}

variable {Y : ComplexMat m} {d : Idx m → ℂ} {i j k : Fin m}
open Pencil

theorem edge_val {α : ℂ} (h : Aligned Y j α) (e : Edge Y j i) :
    Y (.inl j) (.inl i) ≠ 0 ∨ Y (.inl j) (.inr i) ≠ 0 := by
  obtain ⟨b,l,rfl,v⟩ := e
  by_contra! t
  unfold Aligned at h
  cases b <;> cases l <;> simp [halfIdx,signIndex] at t v <;> simp [h,t] at v

theorem fork_equation {x y z w A B C D : ℂ} (v : x≠0 ∨ y≠0) (t : z≠0 ∨ w≠0)
    (b : x*w=z*y) (p : A*x+B*y=0) (q : C*z+D*w=0) : A*D-C*B=0 := by
  have u : C*x+D*y=0 := by
    rcases t with n|n
    · apply mul_left_cancel₀ n
      linear_combination x*q-D*b
    · apply mul_left_cancel₀ n
      linear_combination y*q+C*b
  rcases v with n|n
  · apply mul_left_cancel₀ n
    linear_combination D*p-B*u
  apply mul_left_cancel₀ n
  linear_combination A*u-C*p

theorem fork (a : AlgebraicIndependent ℚ d) (g : Direction d Y) (r : Y.rank≤2)
    (s : Edge Y j i) (t : Edge Y k i) (v : j≠k)
    {α : ℂ} (e : α*α= -1)
    (u : Aligned Y i α) (h : Aligned Y j (-α)) (l : Aligned Y k (-α)) : False := by
  have z : α≠0 := fun n => by simp [n] at e
  apply minor_ne a (s.ne g).symm (t.ne g).symm v
  have b := parallel a g.flip (by rw [rank_transpose]; exact r) i (.inl j) (.inl k)
  simp only [transpose_apply] at b
  apply fork_equation _ _ _ (block_equation g e u h) (block_equation g e u l)
  · simpa [z] using edge_val h s
  · simpa [z] using edge_val l t
  · linear_combination α*b

def blades (Y : ComplexMat m) (l u : Idx m) :=
  of fun p q => Y p l*Y q u-Y p u*Y q l
def Commutes (H : ComplexMat m) := std m ℂ*H=H*std m ℂ
def Silent (Y : ComplexMat m) := ∀ l u, Commutes (blades Y l u)

theorem block_zero (g : Direction d Y) {l : Idx m} (e : halfIdx l=i) :
    Y (.inl i) l=0 ∧ Y (.inr i) l=0 := by
  subst i
  cases l
  · exact ⟨g.diag _,g.mate _⟩
  exact ⟨g.mate _,g.diag _⟩

theorem commute_entries (t : Commutes Y) (i j : Fin m) :
    Y (.inl i) (.inl j)=Y (.inr i) (.inr j) ∧
    Y (.inr i) (.inl j)= -Y (.inl i) (.inr j) := by
  have k (v : Idx m) := congrArg (fun Z : ComplexMat m => Z (.inl i) v) t
  exact ⟨by simpa [std_blocks,Matrix.mul_apply,Fintype.sum_sum_type,Matrix.one_apply] using
    (k (.inr j)).symm,by simpa [std_blocks,Matrix.mul_apply,Fintype.sum_sum_type,Matrix.one_apply] using k (.inl j)⟩

end Pole

end SP03.Series.Gauge.Plane
end

