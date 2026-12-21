module
public import SP03.PlaneSound

/-! In dimension six, the two isotropy equations force local rank at most one. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge.Plane
open Matrix


namespace Pole


variable {m : ℕ} {Y G : ComplexMat m} {d : Idx m → ℂ} {i j k : Fin m}
open Pencil

def Allowed (i j : Fin m) := i≠j ∧ ((i.val<3 ∧ j.val<3) ∨ i.val=2 ∨ j.val=2)
def Network (Y : ComplexMat m) := ∀ ⦃i j⦄, Edge Y i j → Allowed i j

theorem Network.flip (n : Network Y) : Network Yᵀ := by
  intro i j p
  have q : Edge Y j i := by simpa using p.flip
  have r := n q
  unfold Allowed at *
  omega

theorem only_third {n : Fin m} (u : Allowed i j) (v : Allowed i k) (w : j≠k)
    (s : Allowed n j) (t : Allowed n k) : n=i := by unfold Allowed at *; omega

theorem away (net : Network Y) {l : Idx m} (h : ¬ Allowed i (halfIdx l)) :
    Y (.inl i) l=0 ∧ Y (.inr i) l=0 :=
  ⟨by_contra fun e => h (net ⟨true,l,rfl,e⟩),by_contra fun e => h (net ⟨false,l,rfl,e⟩)⟩

theorem wedge_sum (g : Direction d Y) (l u : Idx m) :
    ∑ i : Fin m, (Y (.inl i) l * Y (.inr i) u - Y (.inl i) u * Y (.inr i) l)=0 := by
  have q := congrArg (fun A : ComplexMat m => A l u) g.origin.1.1
  simp [std_blocks,Matrix.mul_apply,Fintype.sum_sum_type,Matrix.one_apply] at q
  rw [Finset.sum_sub_distrib]
  simp only [mul_comm] at q ⊢
  linear_combination q

theorem across (g : Direction d Y) (net : Network Y) (i : Fin m) (l u : Idx m)
    (h : halfIdx l≠halfIdx u) :
    Y (.inl i) l * Y (.inr i) u=Y (.inl i) u * Y (.inr i) l := by
  by_cases a : Allowed i (halfIdx l)
  swap
  · obtain ⟨x,y⟩ := away net a
    simp [x,y]
  by_cases c : Allowed i (halfIdx u)
  swap
  · obtain ⟨x,y⟩ := away net c
    simp [x,y]
  have w := wedge_sum g l u
  rw [Finset.sum_eq_single i _ (by simp)] at w
  · exact sub_eq_zero.mp w
  intro n _ b
  by_cases s : Allowed n (halfIdx l)
  swap
  · obtain ⟨x,y⟩ := away net s
    simp [x,y]
  by_cases t : Allowed n (halfIdx u)
  swap
  · obtain ⟨x,y⟩ := away net t
    simp [x,y]
  exact False.elim (b (only_third a c h s t))


theorem three_parallel (g : Direction d Y) (net : Network Y) (i : Fin m) (l u : Idx m) :
    Y (.inl i) l * Y (.inr i) u=Y (.inl i) u * Y (.inr i) l := by
  by_cases e : halfIdx l=halfIdx u
  · by_cases w : ∃ k, k≠halfIdx l ∧ Edge Y i k
    · obtain ⟨k,t,h⟩ := w
      obtain ⟨v,p,n⟩ := h.column
      have a := across g net i v l (by rw [p]; exact t)
      have b := across g net i v u (by rw [p,← e]; exact t)
      rcases n with n|n
      · apply mul_left_cancel₀ n
        linear_combination Y (.inl i) l*b-Y (.inl i) u*a
      · apply mul_left_cancel₀ n
        linear_combination Y (.inr i) l*b-Y (.inr i) u*a
    have q := wedge_sum g.flip (.inl i) (.inr i)
    simp only [transpose_apply] at q
    rw [Finset.sum_eq_single (halfIdx l) _ (by simp)] at q
    · cases l with
      | inl j =>
        cases u with
        | inl k => change j=k at e; subst k; rfl
        | inr k => change j=k at e; subst k; simpa [mul_comm] using sub_eq_zero.mp q
      | inr j =>
        cases u with
        | inr k => change j=k at e; subst k; rfl
        | inl k => change j=k at e; subst k; simpa [mul_comm] using (sub_eq_zero.mp q).symm
    intro k _ v
    have h : ¬Edge Y i k := fun x => w ⟨k,v,x⟩
    have h₁ : Y (.inl i) (.inl k)=0 := by_contra fun n => h ⟨true,_,rfl,n⟩
    have h₂ : Y (.inl i) (.inr k)=0 := by_contra fun n => h ⟨true,_,rfl,n⟩
    simp [h₁,h₂]
  exact across g net i l u e

end Pole

end SP03.Series.Gauge.Plane
end
