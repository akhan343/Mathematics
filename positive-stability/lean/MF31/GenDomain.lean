module

public import Mathlib.Tactic

/-! The box for a two-dimensional invariant plane and an arbitrary quotient. -/
@[expose] public section

namespace MF31.Cube
noncomputable section

abbrev Point (m : ℕ) := Fin (m+2) → ℝ

variable {m : ℕ}

def box : Set (Point m) := Set.Icc (fun _ => -1) (fun _ => 1)
def rev (p : Point m) (i : Fin (m+2)) := if i.val < m then -p i else p i
def height (p : Point m) := 1 - Finset.univ.sup' Finset.univ_nonempty
  (fun i : Fin (m+2) => if i.val < m then |p i| else 0)

structure Witness (F : Point m → Point m) : Prop where
  cont : ContinuousOn F box
  nz : ∀ p ∈ box, F p ≠ 0
  odd : ∀ p ∈ box, (∃ i : Fin (m+2), i.val < m ∧ |p i| = 1) → F (rev p) = - F p
  side : ∀ p ∈ box, (∃ i : Fin (m+2), m ≤ i.val ∧ |p i| = 1) →
    ∀ i, F p i = if i.val < m then p i else height p * p i

theorem height_eq_one (p : Point m) (h : ∀ i : Fin (m+2), i.val < m → p i = 0) :
    height p = 1 := by
  have he : (fun i : Fin (m+2) => if i.val < m then |p i| else 0) = fun _ => (0:ℝ) := by
    funext i
    split
    · next hi => rw [h i hi, abs_zero]
    · rfl
  rw [height, he]
  simp

theorem height_eq_zero (p : Point m) (hp : p ∈ box)
    (hb : ∃ i : Fin (m+2), i.val < m ∧ |p i| = 1) : height p = 0 := by
  unfold height
  apply sub_eq_zero.mpr
  apply le_antisymm
  · obtain ⟨i,hi,h⟩ := hb
    rw [← h, Finset.le_sup'_iff]
    exact ⟨i,Finset.mem_univ _,by simp [hi]⟩
  · apply Finset.sup'_le
    intro i _
    split
    · exact abs_le.mpr ⟨hp.1 i, hp.2 i⟩
    · exact zero_le_one

theorem height_rev (p : Point m) : height (rev p) = height p := by
  unfold height
  congr 2
  funext i
  by_cases hi : i.val < m <;> simp [rev, hi]

theorem continuous_height : Continuous (height (m := m)) := by
  unfold height
  refine continuous_const.sub ?_
  refine Continuous.finset_sup'_apply
    (f := fun (i : Fin (m+2)) (p : Point m) => if i.val < m then |p i| else 0)
    Finset.univ_nonempty ?_
  intro i _
  by_cases hi : i.val < m
  · simp only [hi, ite_true]
    fun_prop
  · simp only [hi, ite_false]
    exact continuous_const

end
end MF31.Cube
