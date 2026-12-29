module
public import FR09.Data

/-! A weighted pair of complementary Hermitian matrices from a skew conference core. -/
@[expose] public section
noncomputable section
open Matrix
namespace FR09

/-- Split the two squared column lengths s and L+1−s between rows of weights L and 1. -/
theorem split_weights (L s : ℝ) (hL : 1 < L) (hs : 0 ≤ s) (hs' : s ≤ 1) :
    ∃ t y u v : ℝ, t^2 + y^2 = 1 ∧ u^2 + v^2 = 1 ∧
      L * t^2 + u^2 = s ∧ L * (t*y) + u*v = 0 := by
  let a := s * (1-s) / (L+1-2*s)
  let b := s-a
  have hD : 0 < L+1-2*s := by linarith
  have ha : 0 ≤ a := div_nonneg (mul_nonneg hs (sub_nonneg.mpr hs')) hD.le
  have ha' : a ≤ s := (div_le_iff₀ hD).mpr (by nlinarith)
  have hb : 0 ≤ b := sub_nonneg.mpr ha'
  have hb' : b ≤ 1 := by unfold b; linarith
  have hL' : 0 < L := by linarith
  have hid : a * (L-a) = b * (1-b) := by
    have he : a * (L+1-2*s) = s*(1-s) := div_mul_cancel₀ _ hD.ne'
    unfold b
    linear_combination he
  let t := Real.sqrt (a/L)
  let y := Real.sqrt (1-a/L)
  let u := Real.sqrt b
  let w := Real.sqrt (1-b)
  have ht : t^2 = a/L := Real.sq_sqrt (div_nonneg ha hL'.le)
  have hy : y^2 = 1-a/L :=
    Real.sq_sqrt (sub_nonneg.mpr ((div_le_one hL').mpr (by linarith)))
  have hu : u^2 = b := Real.sq_sqrt hb
  have hw : w^2 = 1-b := Real.sq_sqrt (by linarith)
  refine ⟨t,y,u,-w,by rw [ht,hy]; ring,by rw [hu,neg_sq,hw]; ring,?_,?_⟩
  · rw [ht,hu,mul_div_cancel₀ _ hL'.ne']
    unfold b
    ring
  · have he : (L * (t*y))^2 = (u*w)^2 := by
      rw [mul_pow, mul_pow, mul_pow, ht, hy, hu, hw, ← hid]
      field_simp
    have he' : L * (t*y) = u*w := by
      apply (sq_eq_sq₀ (by unfold t y; positivity) (by unfold u w; positivity)).mp he
    rw [he', mul_neg, add_neg_cancel]

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {W : Matrix κ κ ℂ}

def off (κ : Type*) [DecidableEq κ] : Matrix κ κ ℂ := allOne κ - 1

def phase (W : Matrix κ κ ℂ) (t y : ℝ) : Matrix κ κ ℂ :=
  (t : ℂ) • off κ + (y : ℂ) • W

structure PhasePair (A B : Matrix κ κ ℂ) (N : ℕ) : Prop where
  hermA : Aᴴ = A
  hermB : Bᴴ = B
  diagA : ∀ i, A i i = 0
  diagB : ∀ i, B i i = 0
  flatA : ∀ i j, i ≠ j → ‖A i j‖ = 1
  flatB : ∀ i j, i ≠ j → ‖B i j‖ = 1
  comm : A * B = B * A
  balance : ((N : ℂ) - 1) • (A * A) + B * B =
    ((N : ℂ) * (Fintype.card κ - 1 : ℂ)) • (1 : Matrix κ κ ℂ)

theorem SkewCore.left (h : SkewCore W) : allOne κ * W = 0 := by
  have he : (allOne κ)ᴴ = allOne κ := by ext; simp [allOne]
  simpa [he, h.herm] using congrArg Matrix.conjTranspose h.rows

theorem SkewCore.hermPhase (h : SkewCore W) (t y : ℝ) : (phase W t y)ᴴ = phase W t y := by
  have he : (allOne κ)ᴴ = allOne κ := by ext; simp [allOne]
  simp [phase, off, he, h.herm]

theorem SkewCore.diagPhase (h : SkewCore W) (t y : ℝ) (i : κ) : phase W t y i i = 0 := by
  simp [phase, off, allOne, h.diag]

theorem SkewCore.flatPhase (h : SkewCore W) {t y : ℝ} (ht : t^2+y^2=1)
    (i j : κ) (hne : i ≠ j) : ‖phase W t y i j‖ = 1 := by
  rw [Complex.norm_def]
  rcases h.signs i j hne with e|e <;>
    simp [phase, off, allOne, hne, e, Complex.normSq_apply, ← sq, ht]

theorem SkewCore.mulPhase (h : SkewCore W) (t y u v : ℝ) :
    phase W t y * phase W u v =
      (↑(t*u) : ℂ) • (off κ * off κ) + (↑(y*v) : ℂ) • (W * W) -
      (↑(t*v + y*u) : ℂ) • W := by
  have hl : off κ * W = -W := by simp [off, Matrix.sub_mul, h.left]
  have hr : W * off κ = -W := by simp [off, Matrix.mul_sub, h.rows]
  simp only [phase, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    hl, hr, Complex.ofReal_add, Complex.ofReal_mul, add_smul, smul_neg]
  module

theorem SkewCore.phasePair (h : SkewCore W) {N : ℕ}
    (hN : 2 < N) (hq : N < Fintype.card κ) :
    ∃ A B : Matrix κ κ ℂ, PhasePair A B N := by
  let q : ℝ := Fintype.card κ
  have hn : 2 < (N : ℝ) := by exact_mod_cast hN
  have hq' : (N : ℝ) + 1 ≤ q := by unfold q; exact_mod_cast (Nat.succ_le_of_lt hq)
  have hd : 0 < q-1 := by linarith
  obtain ⟨t,y,u,v,ht,hu,he,hz⟩ := split_weights (N-1) (N/(q-1)) (by linarith)
    (by positivity) ((div_le_one hd).mpr (by linarith))
  refine ⟨phase W t y, phase W u v, h.hermPhase _ _, h.hermPhase _ _,
    h.diagPhase _ _, h.diagPhase _ _, h.flatPhase ht, h.flatPhase hu, ?_, ?_⟩
  · rw [h.mulPhase, h.mulPhase]
    simp only [mul_comm u t, mul_comm v y, mul_comm u y, mul_comm v t, add_comm (y*u)]
  · have hoff : off κ * off κ = (W * W) + ((q : ℂ) - 1) • off κ := by
      have hj : allOne κ * allOne κ = (q : ℂ) • allOne κ := by
        ext i j
        simp [Matrix.mul_apply, allOne, q]
      rw [h.square, off, Matrix.sub_mul, Matrix.mul_sub, hj, Matrix.one_mul, Matrix.mul_one]
      simp only [q, Complex.ofReal_natCast]
      module
    have hbal : (N-1 : ℝ) * (t*t) * (q-1) + u*u*(q-1) = N := by
      rw [← add_mul, ← sq, ← sq, he, div_mul_cancel₀ _ hd.ne']
    have hcy : (N-1 : ℝ) * (t*t + y*y) + (u*u + v*v) = N := by
      simp only [← sq, ht, hu]
      ring
    have hcz : (N-1 : ℝ) * (t*y+y*t) + (u*v+v*u) = 0 := by linear_combination 2*hz
    have eqc := congrArg Complex.ofReal hbal
    have eqy := congrArg Complex.ofReal hcy
    have eqz := congrArg Complex.ofReal hcz
    rw [h.mulPhase, h.mulPhase, hoff]
    have heq : (Fintype.card κ : ℂ) = (q : ℂ) := by simp [q]
    push_cast at eqc eqy eqz ⊢
    trans (N : ℂ) • (W * W) + (N : ℂ) • off κ - (0 : ℂ) • W
    · conv_rhs =>
        lhs
        lhs
        rw [← eqy]
      conv_rhs =>
        lhs
        rhs
        rw [← eqc]
      conv_rhs =>
        rhs
        rw [← eqz]
      module
    · rw [h.square, off, heq]
      module

end FR09
