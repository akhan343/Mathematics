import Mathlib

/-! The mixed strips in the two-dimensional block construction.
Indexing starts at zero. Slopes i+1 give a concrete choice of pairwise
distinct coefficient lines, all different from the horizontal line. -/
namespace TR05
set_option autoImplicit false

def shiftIndex (l i : ℕ) : ℕ := if i + 2 < l then i + 2 else i + 2 - l

theorem shiftIndex_ne {l i : ℕ} (hl : 4 ≤ l) (hi : i < l) :
    shiftIndex l i ≠ i := by
  unfold shiftIndex
  split <;> omega

theorem shiftIndex_perm {l : ℕ} (hl : 4 ≤ l) :
    Function.Bijective (fun i : Fin l =>
      (⟨shiftIndex l i, by unfold shiftIndex; split <;> omega⟩ : Fin l)) := by
  apply (Finite.injective_iff_bijective).mp
  intro x y h
  have e := congrArg Fin.val h
  change shiftIndex l x = shiftIndex l y at e
  unfold shiftIndex at e
  split_ifs at e <;> apply Fin.ext <;> omega

def slope (i : ℕ) : ℝ := i + 1

def Strip (l : ℕ) (collision : Bool) (x : ℕ → ℝ × ℝ) : Prop :=
  (∀ i < l, (collision = false ∨ 2 ≤ i) → (x i).2 = slope i * (x i).1) ∧
  (collision = true → (x 0).2 = (x 1).1 ∧ (x 1).2 = 0)

private theorem two_lines {i j : ℕ} (h : i ≠ j) (v : ℝ × ℝ)
    (hi : v.2 = slope i * v.1) (hj : v.2 = slope j * v.1) : v = 0 := by
  have hne : slope i ≠ slope j := by
    unfold slope
    intro he
    exact h (by exact_mod_cast add_right_cancel he)
  have hx : v.1 = 0 :=
    (mul_eq_zero.mp (show (slope i - slope j) * v.1 = 0 by
      rw [sub_mul,← hi,← hj,sub_self])).resolve_left (sub_ne_zero.mpr hne)
  exact Prod.ext hx (by simp [hi,hx])

private theorem horizontal_line (i : ℕ) (v : ℝ × ℝ)
    (hi : v.2 = slope i * v.1) (hz : v.2 = 0) : v = 0 := by
  have hpos : 0 < slope i := by unfold slope; positivity
  exact Prod.ext ((mul_eq_zero.mp (hi.symm.trans hz)).resolve_left hpos.ne') hz

/-- The two mixed strips have zero simultaneous kernel, including the
length-two Jordan chain at the collision. -/
theorem shift_injective {l : ℕ} (hl : 4 ≤ l) {c : Bool}
    {x y : ℕ → ℝ × ℝ} (hx : Strip l c x) (hy : Strip l c y)
    (h : ∀ i < l, y (shiftIndex l i) = x i) : ∀ i < l, x i = 0 := by
  have ordinary (i : ℕ) (hi : i < l) (ha : c = false ∨ 2 ≤ i)
      (hb : c = false ∨ 2 ≤ shiftIndex l i) : x i = 0 := by
    apply two_lines (shiftIndex_ne hl hi).symm _ (hx.1 i hi ha)
    rw [← h i hi]
    exact hy.1 _ (by unfold shiftIndex; split <;> omega) hb
  cases hc : c with
  | false => exact fun i hi => ordinary i hi (.inl hc) (.inl hc)
  | true =>
    have hx1 : x 1 = 0 := by
      apply horizontal_line 3 _ _ (hx.2 hc).2
      have he : y 3 = x 1 := by simpa [shiftIndex,show 3 < l by omega] using h 1 (by omega)
      rw [← he]
      exact hy.1 3 (by omega) (.inr (by omega))
    have hx0 : x 0 = 0 := by
      apply horizontal_line 2
      · have he : y 2 = x 0 := by simpa [shiftIndex,show 2 < l by omega] using h 0 (by omega)
        rw [← he]
        exact hy.1 2 (by omega) (.inr (by omega))
      · rw [(hx.2 hc).1,hx1]; rfl
    have hy1 : y 1 = 0 := by
      apply horizontal_line (l-1) _ _ (hy.2 hc).2
      have he : shiftIndex l (l-1) = 1 := by unfold shiftIndex; split <;> omega
      have eq : y 1 = x (l-1) := by simpa only [he] using h (l-1) (by omega)
      rw [eq]
      exact hx.1 (l-1) (by omega) (.inr (by omega))
    intro i hi
    by_cases hsmall : i < 2
    · rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
      · exact hx0
      · exact hx1
    by_cases hsmall' : shiftIndex l i < 2
    · apply horizontal_line i _ (hx.1 i hi (.inr (by omega)))
      rw [← h i hi]
      rcases (show shiftIndex l i = 0 ∨ shiftIndex l i = 1 by omega) with he|he
      · rw [he,(hy.2 hc).1,hy1]; rfl
      · rw [he,hy1]; rfl
    exact ordinary i hi (.inr (by omega)) (.inr (by omega))

theorem block_capacity (k n : ℕ) (hk : 2 ≤ k) (hn : k ≤ n) :
    (k * (n-k+1)) * (2*k + n + n - 2) + 2*k*(k-1)^2 = 2*k*n*n := by
  zify [hn,show 1 ≤ k by omega,show 2 ≤ 2*k+n+n by omega]
  ring

end TR05
