module

public import MF31.Domain

@[expose] public section

namespace MF31.Box
noncomputable section

/-- Continuous nonnegative coefficients expressing multiplication by the last two
coordinates on the real invariant plane. At each point at most two coefficients of
the quadratic combination are nonzero. -/
structure Weights (D : Matrix (Fin 2) (Fin 2) ℝ) where
  a : Point → ℝ
  b : Point → ℝ
  c : Point → ℝ
  s : Point → ℝ
  ca : Continuous a
  cb : Continuous b
  cc : Continuous c
  cs : Continuous s
  pos : ∀ p ∈ box, 0 ≤ a p ∧ 0 ≤ b p ∧ 0 ≤ c p ∧ 0 ≤ s p ∧
    0 < a p + b p + c p + s p
  edge : ∀ p, a p = 0 ∨ b p = 0 ∨ c p = 0
  eq : ∀ p, a p • (1 : Matrix (Fin 2) (Fin 2) ℝ) + b p • D + c p • (D*D) =
    !![p 3, -(p 4); p 4, p 3]
  side : ∀ p ∈ box, (∃ i : Fin 5, 3 ≤ i.val ∧ |p i| = 1) → s p = 0
  rev_eq : ∀ p, a (rev p) = a p ∧ b (rev p) = b p ∧ c (rev p) = c p ∧ s (rev p) = s p

private theorem side_bound (p : Point) (hp : p ∈ box) :
    max |p 3| |p 4| ≤ 1 :=
  max_le (abs_le.mpr ⟨hp.1 3,hp.2 3⟩) (abs_le.mpr ⟨hp.1 4,hp.2 4⟩)

theorem nonempty_weights (x y : ℝ) (hx : 0 < x) (hy : y ≠ 0) :
    Nonempty (Weights !![-x,-y;y,-x]) := by
  let d := x^2 + y^2
  have hd : 0 < d := by unfold d; positivity
  have ht : 0 < 2*x := by positivity
  let v (p : Point) := p 4 / y
  let u (p : Point) := p 3 + x * v p
  let c (p : Point) := max 0 (max (-u p / d) (-v p / (2*x)))
  let a (p : Point) := u p + c p * d
  let b (p : Point) := v p + c p * (2*x)
  let s (p : Point) := 1 - max |p 3| |p 4|
  have hc : Continuous c := by unfold c u v; fun_prop
  refine ⟨a,b,c,s,?_,?_,hc,?_,?_,?_,?_,?_,?_⟩
  · unfold a u v
    fun_prop
  · unfold b v
    fun_prop
  · unfold s
    fun_prop
  · intro p hp
    have h₁ : 0 ≤ c p := le_max_left _ _
    have h₂ : -u p / d ≤ c p := (le_max_left _ _).trans (le_max_right _ _)
    have h₃ : -v p / (2*x) ≤ c p := (le_max_right _ _).trans (le_max_right _ _)
    have ha : 0 ≤ a p := by unfold a; linarith [(div_le_iff₀ hd).mp h₂]
    have hb : 0 ≤ b p := by unfold b; linarith [(div_le_iff₀ ht).mp h₃]
    have hs : 0 ≤ s p := sub_nonneg.mpr (side_bound p hp)
    refine ⟨ha,hb,h₁,hs,?_⟩
    by_contra! h
    have h₄ : c p = 0 := by linarith
    have h₅ : a p = 0 := by linarith
    have h₆ : b p = 0 := by linarith
    have h₇ : s p = 0 := by linarith
    have hv : v p = 0 := by simpa [b,h₄] using h₆
    have hp4 : p 4 = 0 := (div_eq_zero_iff.mp hv).resolve_right hy
    have hp3 : p 3 = 0 := by simpa [a,u,hv,h₄] using h₅
    simp [s,hp3,hp4] at h₇
  · intro p
    rcases max_choice 0 (max (-u p / d) (-v p / (2*x))) with h | h
    · exact Or.inr (Or.inr h)
    rcases max_choice (-u p / d) (-v p / (2*x)) with hu | hv
    · left
      unfold a c
      rw [h, hu, div_mul_cancel₀ _ hd.ne', add_neg_cancel]
    · right; left
      unfold b c
      rw [h, hv, div_mul_cancel₀ _ ht.ne', add_neg_cancel]
  · intro p
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [a,b,d,u,v] <;> field_simp <;> ring
  · rintro p hp ⟨i,hi,he⟩
    apply sub_eq_zero.mpr
    apply le_antisymm _ (side_bound p hp)
    rw [← he]
    have : i = 3 ∨ i = 4 := by omega
    rcases this with rfl | rfl
    · exact le_max_left _ _
    · exact le_max_right _ _
  · intro p
    simp [a,b,c,s,u,v,rev]

end
end MF31.Box
