module
public import FR09.Phases

/-! A necessary bound for the *weighted pair*, without restricting the two phases to a core. -/
@[expose] public section
noncomputable section
open Matrix Unitary Finset
open scoped ComplexOrder
namespace FR09

variable {κ : Type*} [Fintype κ]

theorem odd_trace_bound (x : κ → ℝ) (ho : Odd (Fintype.card κ)) (hz : ∑ i, x i = 0)
    {R : ℝ} (hr : 0 ≤ R) (hb : ∀ i, (x i)^2 ≤ R^2) :
    ∑ i, (x i)^2 ≤ ((Fintype.card κ : ℝ)-1)*R^2 := by
  let p := fun i => 0 ≤ x i
  have h (i : κ) : |x i| ≤ R := by
    apply (sq_le_sq₀ (abs_nonneg _) hr).mp
    rw [sq_abs]; exact hb i
  have hp : ∑ i, ((x i)^2 + R*x i) ≤ ∑ i, if p i then 2*R^2 else 0 := by
    apply sum_le_sum
    intro i _
    obtain ⟨hi,hj⟩ := abs_le.mp (h i)
    simp only [p]
    split <;> nlinarith [hb i]
  have hn : ∑ i, ((x i)^2 - R*x i) ≤ ∑ i, if ¬p i then 2*R^2 else 0 := by
    apply sum_le_sum
    intro i _
    obtain ⟨hi,hj⟩ := abs_le.mp (h i)
    simp only [p]
    split
    · nlinarith [hb i]
    · rename_i H
      have := not_not.mp H
      nlinarith
  rw [sum_add_distrib, ← mul_sum, hz, mul_zero, add_zero, ← sum_filter, sum_const,
    nsmul_eq_mul] at hp
  rw [sum_sub_distrib, ← mul_sum, hz, mul_zero, sub_zero, ← sum_filter, sum_const,
    nsmul_eq_mul] at hn
  have hc := card_filter_add_card_filter_not (s := univ) p
  rw [card_univ] at hc
  rw [Nat.odd_iff] at ho
  rcases le_total (univ.filter p).card (univ.filter fun i => ¬ p i).card with ha|ha
  · have hh : 2 * ((univ.filter p).card : ℝ) + 1 ≤ Fintype.card κ := by
      exact_mod_cast (show 2 * (univ.filter p).card + 1 ≤ Fintype.card κ by omega)
    nlinarith [mul_le_mul_of_nonneg_right hh (sq_nonneg R)]
  · have hh : 2 * ((univ.filter fun i => ¬p i).card : ℝ) + 1 ≤ Fintype.card κ := by
      exact_mod_cast (show 2 * (univ.filter fun i => ¬p i).card + 1 ≤ Fintype.card κ by omega)
    nlinarith [mul_le_mul_of_nonneg_right hh (sq_nonneg R)]

variable [DecidableEq κ] {A B : Matrix κ κ ℂ} {N : ℕ}

theorem PhasePair.size_bound (p : PhasePair A B N) (ho : Odd (Fintype.card κ))
    (hq : 1 < Fintype.card κ) (hn : 1 < N) : N ≤ Fintype.card κ := by
  let q : ℝ := Fintype.card κ
  have hq' : 1 < q := by unfold q; exact_mod_cast hq
  have hn' : 1 < (N : ℝ) := by exact_mod_cast hn
  have ha : A.IsHermitian := p.hermA
  have htr : ∑ i, ha.eigenvalues i = 0 := by
    apply Complex.ofReal_injective
    have he := ha.trace_eq_sum_eigenvalues
    simp only [RCLike.ofReal_eq_complex_ofReal] at he
    rw [Complex.ofReal_sum, ← he]
    simp [Matrix.trace, p.diagA]
  have hsq : (A * A).trace = (q : ℂ) * (q - 1 : ℂ) := by
    have he (i j : κ) : A i j * A j i = 1 - (if i = j then 1 else 0) := by
      by_cases hij : i = j
      · subst j; simp [p.diagA]
      have hji : A j i = star (A i j) := by rw [← conjTranspose_apply, p.hermA]
      rw [hji, Complex.star_def, Complex.mul_conj', p.flatA i j hij]
      simp [hij]
    simp [Matrix.trace, Matrix.mul_apply, he, sum_sub_distrib, q]
    ring
  let D := conjStarAlgAut ℂ (Matrix κ κ ℂ) (star ha.eigenvectorUnitary)
  have hd : D A = diagonal (fun i => (ha.eigenvalues i : ℂ)) :=
    ha.conjStarAlgAut_star_eigenvectorUnitary
  have hsum : ∑ i, (ha.eigenvalues i)^2 = q*(q-1) := by
    have ht : (D (A*A)).trace = (A*A).trace := by
      unfold D
      rw [conjStarAlgAut_star_apply, trace_mul_cycle, ← Unitary.coe_star, Unitary.coe_mul_star_self, Matrix.one_mul]
    rw [map_mul, hd, diagonal_mul_diagonal, trace_diagonal, hsq] at ht
    apply Complex.ofReal_injective
    simpa [pow_two] using ht
  let c : ℝ := N*(q-1)/(N-1 : ℝ)
  have hc : 0 ≤ c := div_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith)) (by linarith)
  have hb (i : κ) : (ha.eigenvalues i)^2 ≤ (Real.sqrt c)^2 := by
    have hh : (D B)ᴴ = D B := by
      rw [← Matrix.star_eq_conjTranspose, ← map_star, Matrix.star_eq_conjTranspose, p.hermB]
    have hpos : 0 ≤ ((D B)ᴴ * D B) i i := (posSemidef_conjTranspose_mul_self (D B)).diag_nonneg
    have he := congrArg D p.balance
    simp only [map_add, map_smul, map_mul, map_one, hd, diagonal_mul_diagonal] at he
    rw [hh, eq_sub_iff_add_eq'.mpr he] at hpos
    rw [Real.sq_sqrt hc]
    apply (le_div_iff₀ (by linarith : (0 : ℝ) < N-1)).mpr
    have hh' := (Complex.nonneg_iff.mp hpos).1
    simp [Matrix.sub_apply, Matrix.smul_apply, diagonal_apply_eq] at hh'
    unfold q
    nlinarith [hh']
  have hh := odd_trace_bound _ ho htr (Real.sqrt_nonneg _) hb
  rw [hsum, Real.sq_sqrt hc] at hh
  have hqc : q ≤ c := le_of_mul_le_mul_right (by rwa [mul_comm _ c] at hh)
    (by linarith : 0 < q-1)
  have he := (le_div_iff₀ (by linarith : (0 : ℝ) < N-1)).mp hqc
  have : (N : ℝ) ≤ q := by nlinarith
  unfold q at this
  exact_mod_cast this

/-- A sharp threshold for the weighted-pair subclass in every odd skew-core order. -/
theorem phasePair_iff {W : Matrix κ κ ℂ} (hw : SkewCore W)
    (ho : Odd (Fintype.card κ)) (hq : 1 < Fintype.card κ)
    (hn : 2 < N) (he : Even N) :
    (∃ A B : Matrix κ κ ℂ, PhasePair A B N) ↔ N < Fintype.card κ := by
  refine ⟨?_, hw.phasePair hn⟩
  rintro ⟨A,B,p⟩
  have h := p.size_bound ho hq (by omega)
  rw [Nat.odd_iff] at ho
  rw [Nat.even_iff] at he
  omega

end FR09
