module
public import Mathlib
@[expose] public section
/-! From bounds on the determinant at every scale to the sum of singular
values. The proof uses an antiderivative on a compact interval. -/
open Real Matrix Finset
noncomputable section
namespace RA18.Radial
variable {r : ℕ}

private def g (a x : ℝ) := 2*a*arctan (a*x) - log (1+(a*x)^2) / x

private lemma g_deriv (a x : ℝ) (hx : 0 < x) :
    HasDerivAt (g a) (log (1+(a*x)^2) / x^2) x := by
  have h := (hasDerivAt_id' x).const_mul a
  have h1 := h.arctan.const_mul (2*a)
  have h2 := (((h.pow 2).const_add 1).log (by simp only [Pi.pow_apply]; positivity)).div (hasDerivAt_id' x) hx.ne'
  convert h1.sub h2 using 1
  · rfl
  simp only [Pi.pow_apply]
  field_simp
  ring

private lemma lower_g (a : ℝ) (ha : 0 ≤ a) : 0 ≤ g a 1 := by
  let f (x : ℝ) := 2*x*arctan x - log (1+x^2)
  have h (x : ℝ) : HasDerivAt f (2 * arctan x) x := by
    have h1 := ((hasDerivAt_id' x).const_mul 2).mul (hasDerivAt_arctan x)
    have h2 := (((hasDerivAt_id' x).pow 2).const_add 1).log (by simp only [Pi.pow_apply]; positivity)
    convert h1.sub h2 using 1
    simp only [Pi.pow_apply]
    field_simp
    ring
  have hm : MonotoneOn f (Set.Ici (0:ℝ)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici _)
      (fun x _ => (h x).continuousAt.continuousWithinAt)
      (fun x _ => (h x).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    rw [(h x).deriv]
    exact mul_nonneg (by norm_num) (arctan_nonneg.mpr (interior_subset hx))
  simpa [g,f] using hm (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ha) ha

private lemma upper_g (a x : ℝ) (ha : 0 ≤ a) (hx : 0 < x) : g a x ≤ π*a := by
  apply (sub_le_self _ (div_nonneg (log_nonneg (le_add_of_nonneg_right
    (sq_nonneg (a*x)))) hx.le)).trans
  nlinarith [mul_le_mul_of_nonneg_left (arctan_lt_pi_div_two (a*x)).le ha]

lemma log_to_sum (a : Fin r → ℝ) (ha : ∀ i, 0 ≤ a i) {L : ℕ} (hl : 1 ≤ L)
    (h : ∀ x : ℝ, 1 ≤ x → x ≤ L →
      log 2 * x ≤ ∑ i, log (1+(a i*x)^2)) :
    log 2 * log L ≤ π * ∑ i, a i := by
  have hl' : (1:ℝ) ≤ L := by exact_mod_cast hl
  let f (x : ℝ) := (∑ i, g (a i) x) - log 2 * log x
  have hd (x : ℝ) (hx : 0 < x) :
      HasDerivAt f ((∑ i, log (1+(a i*x)^2) / x^2) - log 2 * x⁻¹) x :=
    (HasDerivAt.fun_sum (A := fun i y => g (a i) y)
      (fun i _ => g_deriv (a i) x hx)).sub ((hasDerivAt_log hx.ne').const_mul _)
  have hp (x) (hx : x ∈ Set.Icc (1:ℝ) L) := lt_of_lt_of_le zero_lt_one hx.1
  have hm : MonotoneOn f (Set.Icc (1:ℝ) L) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun x hx => (hd x (hp x hx)).continuousAt.continuousWithinAt)
      (fun x hx => (hd x (hp x (interior_subset hx))).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    replace hx := interior_subset hx
    have hpos := hp x hx
    rw [(hd x hpos).deriv,sub_nonneg,← sum_div,le_div_iff₀ (by positivity)]
    convert h x hx.1 hx.2 using 1
    field_simp
  specialize hm (Set.left_mem_Icc.mpr hl') (Set.right_mem_Icc.mpr hl') hl'
  have hlow : 0 ≤ ∑ i, g (a i) 1 := sum_nonneg fun i _ => lower_g _ (ha i)
  have hup : ∑ i, g (a i) L ≤ π * ∑ i, a i := by
    rw [mul_sum]
    exact sum_le_sum (fun i _ => upper_g _ _ (ha i) (zero_lt_one.trans_le hl'))
  simp only [f,log_one,mul_zero,sub_zero] at hm
  linarith

lemma det_formula (G : Matrix (Fin r) (Fin r) ℝ) (hG : G.PosSemidef) (s : ℝ) :
    (1 + s • G).det = ∏ i, (1+s*hG.isHermitian.eigenvalues i) := by
  let V := hG.isHermitian.eigenvectorUnitary
  let e := Unitary.conjStarAlgAut ℝ _ V
  let d := hG.isHermitian.eigenvalues
  have he : G = e (diagonal d) := hG.isHermitian.spectral_theorem
  have hd : (1 + s • diagonal d : Matrix (Fin r) (Fin r) ℝ) =
      diagonal (fun i => 1+s*d i) := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  rw [show 1 + s • G = e (1+s • diagonal d) by rw [map_add,map_one,map_smul,← he],
      hd]
  unfold e
  rw [Unitary.conjStarAlgAut_apply,← Unitary.coe_star]
  simp [d]
  rw [mul_comm (Matrix.det _),mul_assoc,← det_mul,V.property.2,det_one,mul_one]

def spectralSum (G : Matrix (Fin r) (Fin r) ℝ) (hG : G.PosSemidef) :=
  ∑ i, Real.sqrt (hG.isHermitian.eigenvalues i)

theorem nuclear (G : Matrix (Fin r) (Fin r) ℝ) (hG : G.PosSemidef)
    (D : ℝ) (hD : 0 < D) (L : ℕ) (hL : 1 ≤ L)
    (h : ∀ j : ℕ, j ≤ L → ∀ t : ℝ, 0 ≤ t →
      (D/2)^j * (t^2)^j ≤ (Nat.factorial j:ℝ)^2 * (1 + (t^2) • G).det) :
    Real.sqrt (D/2) * log 2 * log L ≤ 2 * π * spectralSum G hG := by
  let b := Real.sqrt (D/2)
  have hb : 0 < b := Real.sqrt_pos.mpr (by positivity)
  let a (i : Fin r) := (2/b)*Real.sqrt (hG.isHermitian.eigenvalues i)
  have ha (i) : 0 ≤ a i := by unfold a; positivity
  have hl := log_to_sum a ha hL
  have key (x : ℝ) (hx : 1 ≤ x) (hu : x ≤ L) :
      log 2 * x ≤ ∑ i, log (1+(a i*x)^2) := by
    let j := ⌊x⌋₊
    have hx' : 0 < x := zero_lt_one.trans_le hx
    have hj : (1:ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j from Nat.le_floor (by simpa using hx))
    have hj' : (j:ℝ) ≤ x := Nat.floor_le hx'.le
    let t : ℝ := (2/b)*x
    have ht : 0 < t := by unfold t; positivity
    have he : (1 + (t^2) • G).det = ∏ i, (1+(a i*x)^2) := by
      rw [det_formula G hG]
      apply prod_congr rfl
      intro i _
      unfold a t
      rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt (hG.eigenvalues_nonneg i)]
      ring
    have hf : (j.factorial:ℝ) ≤ (x:ℝ)^j := by
      exact (show (j.factorial:ℝ) ≤ (j:ℝ)^j by exact_mod_cast Nat.factorial_le_pow j).trans
        (pow_le_pow_left₀ (by positivity) hj' _)
    have hdet : ((2:ℝ)^j)^2 ≤ (1 + (t^2) • G).det := by
      apply le_of_mul_le_mul_left _ (by positivity : 0 < (j.factorial:ℝ)^2)
      refine le_trans ?_ (h j (Nat.floor_le_of_le hu) t ht.le)
      rw [← mul_pow (D/2) (t^2), show (D/2)*t^2 = (2*x)^2 by
            rw [show D/2 = b^2 from (Real.sq_sqrt (by positivity)).symm]
            unfold t
            field_simp, pow_right_comm (2*x), ← mul_pow,mul_comm (j.factorial:ℝ),mul_pow (2:ℝ) x]
      gcongr
    rw [← Real.log_prod (fun i _ => by positivity), ← he]
    refine (le_trans ?_ (Real.log_le_log (by positivity) hdet))
    rw [log_pow,log_pow]
    push_cast
    have hle : x ≤ 2 * (j:ℝ) := by linarith [show x < j+1 from Nat.lt_floor_add_one x]
    nlinarith [mul_le_mul_of_nonneg_left hle (log_nonneg (show (1:ℝ) ≤ 2 by norm_num))]
  specialize hl key
  change b * _ * _ ≤ _
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left hl hb.le).trans ?_
  unfold a spectralSum
  rw [← Finset.mul_sum]
  apply le_of_eq
  field_simp

#print axioms nuclear
end RA18.Radial
