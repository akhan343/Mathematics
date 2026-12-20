module
public import AC11.Seeds

/-! A grouped evaluator for any number of singles and pairs. -/
@[expose] public section
namespace AC11.Grouped
variable {r : ℕ}

def tailOK (k : ℕ) : (s : ℕ) → Rect r (2*k+s) → Bool
 | 0, A => ok k A
 | s+1, A => tailOK k s (drop A)

def evaluate (k : ℕ) : (s : ℕ) → Rect r (2*k+s) → (Fin r → ℤ) → ℤ
 | 0, A, v => run k A v
 | s+1, A, v => evaluate k s (drop A) (jump A v 1) - evaluate k s (drop A) (jump A v (-1))

theorem correct (k s : ℕ) (A : Rect r (2*k+s)) (v : Fin r → ℤ) (h : tailOK k s A) :
    probe A v = evaluate k s A v := by
  induction s generalizing v with
  | zero => exact run_eq k A v h
  | succ s ih =>
    rw [tailOK] at h
    rw [first A,ih _ _ h,ih _ _ h,evaluate]

theorem table (k s : ℕ) (b : Fin (2*k+s) → ℕ)
    (ho : tailOK k s (Small.sample _ b))
    (hz : evaluate k s (Small.sample _ b) (fun _ => 0) = 2^(2*k+s)*q (2*k+s)) :
    IsLeast (positiveValues (2*k+s)) (q (2*k+s)) := by
  rw [minimum_iff]
  refine ⟨Small.sample _ b,Small.sign _ _,?_⟩
  apply mul_left_cancel₀ (pow_ne_zero (2*k+s) (by decide : (2 : ℤ) ≠ 0))
  rw [← glynn,← hz,← correct k s _ _ ho]
  simp only [probe,zero_add]

end AC11.Grouped
