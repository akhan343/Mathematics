module
public import FR09.Square
import Mathlib.Tactic

/-! Sup-norm secant estimate on selected cyclic coordinates. -/
@[expose] public section
noncomputable section
namespace FR09.Cert

variable {d : ℕ} [NeZero d]

abbrev SupPoint (d : ℕ) [NeZero d] := Ind d → ℝ
abbrev Selection (d : ℕ) [NeZero d] := Free d → Option (Ind d)

/-- Each free phase is either fixed or uses a coordinate. -/
def restrictTo (c : Selection d) : SupPoint d →ₗ[ℝ] Vec (Free d) where
  toFun x := WithLp.toLp 2 fun i => (c i).elim 0 x
  map_add' x y := by
    ext i
    cases h : c i <;> simp [h]
  map_smul' t x := by
    ext i
    cases h : c i <;> simp [h]

def squareSystem (a b : ZMod d → ℂ) (c : Selection d) (x : SupPoint d) : SupPoint d :=
  fun i => residual (cyclicReadout d) (cyclicLayout d) (Sum.elim a b) (restrictTo c x) i

def squareLinear (a b : ZMod d → ℂ) (c : Selection d) : SupPoint d →ₗ[ℝ] SupPoint d where
  toFun x := fun i =>
    linearization (cyclicReadout d) (cyclicLayout d) (Sum.elim a b) (restrictTo c x) i
  map_add' x y := by ext i; simp
  map_smul' t x := by ext i; simp

private theorem restricted_bound (c : Selection d) (x : SupPoint d) (i : Free d) :
    |restrictTo c x i| ≤ ‖x‖ := by
  change |(c i).elim 0 x| ≤ ‖x‖
  cases c i with
  | none => simp
  | some j => exact (Real.norm_eq_abs _).symm.le.trans (norm_le_pi_norm x j)

theorem selected_bound (c : Selection d) (x : SupPoint d) :
    ‖(cyclicLayout d).expand (restrictTo c x)‖ ≤ Real.sqrt (2*d) * ‖x‖ := by
  apply uniform_bound (by positivity) (norm_nonneg _)
  · rw [Real.sq_sqrt (by positivity),Fintype.card_sum,ZMod.card]
    push_cast
    linarith
  intro i
  cases i with
  | inl j =>
    change |leftDir (restrictTo c x) j - leftDir (restrictTo c x) (-j)| ≤ _
    simp only [leftDir, neg_neg]
    split_ifs with h₁ h₂ h₃
    · omega
    · rw [sub_zero]
      exact restricted_bound _ _ _
    · rw [zero_sub, abs_neg]
      exact restricted_bound _ _ _
    · simp
  | inr j =>
    change |rightDir (restrictTo c x) j| ≤ _
    unfold rightDir
    split
    · exact restricted_bound _ _ _
    · simp

theorem square_secant {a b : ZMod d → ℂ} (h : Admissible a b)
    (c : Selection d) (x y : SupPoint d) :
    ‖squareSystem a b c x - squareSystem a b c y - squareLinear a b c (x-y)‖ ≤
      16 * (d:ℝ) * (‖x‖ + ‖y‖) * ‖x-y‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  rw [Real.norm_eq_abs]
  let w := cyclicReadout d
  let e := cyclicLayout d
  let z := Sum.elim a b
  change |w.projection i (R z (perm (w.shift i)) (e.expand (restrictTo c x))) -
    w.projection i (R z (perm (w.shift i)) (e.expand (restrictTo c y))) -
    w.projection i (L z (perm (w.shift i)) (e.expand (restrictTo c (x-y))))| ≤ _
  rw [← map_sub, ← map_sub]
  apply (w.bounded i _).trans
  have h₁ := R_secant (Admissible_bound h) (perm (w.shift i))
    (e.expand (restrictTo c x)) (e.expand (restrictTo c y))
  rw [← map_sub, ← map_sub] at h₁
  apply h₁.trans
  calc
    _ ≤ 8 * (Real.sqrt (2*d) * ‖x‖ + Real.sqrt (2*d) * ‖y‖) *
        (Real.sqrt (2*d) * ‖x-y‖) := by
      gcongr <;> apply selected_bound
    _ = _ := by
      rw [← mul_add, show ∀ a b c : ℝ, 8 * (a*b) * (a*c) = 8 * a^2 * b * c by intros; ring,
        Real.sq_sqrt (by positivity)]
      ring

/-- Square rational certificate criterion, including the exact passage to a frame. -/
theorem frame_of_square {a b : ZMod d → ℂ} (h : Admissible a b)
    (c : Selection d) (M : SupPoint d →ₗ[ℝ] SupPoint d) (a₀ b₀ K r : ℝ)
    (hb : 0 ≤ b₀) (hK : 0 ≤ K) (hr : 0 < r)
    (ha : ‖M (squareSystem a b c 0)‖ ≤ a₀)
    (he : ∀ x, ‖x - M (squareLinear a b c x)‖ ≤ b₀ * ‖x‖)
    (hm : ∀ x, ‖M x‖ ≤ K * ‖x‖)
    (hself : a₀ + b₀*r + 16*d*K*r^2 < r) (hcon : b₀ + 32*d*K*r < 1) :
    ExistsETF d := by
  obtain ⟨x,_,hx⟩ := square_zero _ _ M d a₀ b₀ K r (by positivity) hb hK hr
    ha he hm (square_secant h c) hself hcon
  rw [← ZMod.card d] -- replace the target only
  refine frame_of_residual_zero h (cyclicReadout d) (cyclicLayout d) (x := restrictTo c x) ?_
  ext i
  exact congrFun hx i

end FR09.Cert
