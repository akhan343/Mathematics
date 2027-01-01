module

public import MF31.RootCount
import all MF31.RayBound
import all MF31.GenBlock

/-!
# Angular gaps with four unstable roots in order seven

Optimize the aperture in the averaged bound for a selected group of
roots. For the square we may include a stable conjugate pair as well.
-/

@[expose] public section
namespace MF31.Angular
open Real Polynomial ComplexConjugate
noncomputable section

variable {n : ℕ}

private theorem selected (t r : Fin n → ℝ) (ht : ∀ i, |t i| ≤ π)
    (hp : ∀ a, 0 < a → a < π → PeaksAt a fun i => ray (t i) (r i))
    (S : Finset (Fin n)) (hk : 0 < S.card) (hl : S.card < n) :
    π * S.card^2 < 2 * n * ∑ i ∈ S, |t i| := by
  let a := π*S.card/n
  have hn : 0 < (n:ℝ) := by exact_mod_cast hk.trans hl
  have hk' : (S.card:ℝ) < n := by exact_mod_cast hl
  have ha : 0 < a := by unfold a; positivity
  have ha' : a < π := (div_lt_iff₀ hn).mpr (mul_lt_mul_of_pos_left hk' pi_pos)
  have he : n*a = π*S.card := by unfold a; field_simp
  have h := angular_bound_at ha ha'.le t r ht (hp a ha ha')
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul,←Finset.mul_sum] at h
  have h₀ : (S.card:ℝ)*a - ∑ i ∈ S, |t i| ≤ ∑ i, max 0 (a - |t i|) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_sub_distrib]
    exact (Finset.sum_le_sum (fun i _ => le_max_right (0:ℝ) (a-|t i|))).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) (fun _ _ _ =>
        le_max_left _ _))
  have h₁ : (S.card:ℝ)*a < 2*∑ i ∈ S, |t i| := by
    apply (mul_lt_mul_iff_of_pos_left pi_pos).mp
    linarith only [h,mul_le_mul_of_nonneg_left h₀ pi_pos.le,congrArg (· * a) he]
  linarith only [mul_lt_mul_of_pos_left h₁ hn,congrArg (· * (S.card:ℝ)) he]

private theorem enumerate_on_rays (p : ℝ[X]) (hn : 0 < p.natDegree)
    (hc : ∀ i, i ≤ p.natDegree → 0 < p.coeff i) (t r : Fin n → ℝ)
    (ht : ∀ i, |t i| ≤ π)
    (h : ∀ x : ℂ, aeval x p = ∏ i, (x - ray (t i) (r i)))
    (S : Finset (Fin n)) (hk : 0 < S.card) (hl : S.card < n) :
    π * S.card^2 < 2 * n * ∑ i ∈ S, |t i| := by
  refine selected t r ht ?_ S hk hl
  intro a ha ha' b hb x
  rw [←h, ←h]
  exact peak_at ha ha' hn hc b hb x

private theorem ray_of_ne (z : ℂ) (hz : z ≠ 0) : ray z.arg (log ‖z‖) = z := by
  rw [ray,Complex.exp_add,←Complex.ofReal_exp,exp_log (norm_pos_iff.mpr hz),
    Complex.norm_mul_exp_arg_mul_I]

private theorem abs_arg_neg (z : ℂ) (hz : z ≠ 0) : |(-z).arg| = π - |z.arg| := by
  have hb := abs_le.mp z.abs_arg_le_pi
  by_cases h : 0 < z.im ∨ (z.im = 0 ∧ z.re < 0)
  · have hp := Complex.arg_nonneg_iff.mpr (show 0 ≤ z.im by rcases h with h|h <;> linarith)
    rw [Complex.arg_neg_eq_arg_sub_pi_iff.mpr h,abs_of_nonneg hp,
      abs_of_nonpos (by linarith : z.arg - π ≤ 0)]
    ring
  have he : z.im < 0 ∨ z.im = 0 ∧ 0 < z.re := by
    have : z.re ≠ 0 ∨ z.im ≠ 0 := by
      by_contra! ht
      exact hz (Complex.ext ht.1 ht.2)
    grind
  have ht : z.arg ≤ 0 := by
    rcases he with he|he
    · exact (Complex.arg_neg_iff.mpr he).le
    exact (Complex.arg_eq_zero_iff.mpr ⟨he.2.le,he.1⟩).le
  rw [Complex.arg_neg_eq_arg_add_pi_iff.mpr he,abs_of_nonpos ht,
    abs_of_nonneg (by linarith : 0 ≤ z.arg+π)]
  ring

private theorem abs_double (x : ℝ) : |doubleAngle x| = |π - 2*(|x|)| := by
  unfold doubleAngle
  split
  · next h => rw [abs_of_neg h]; ring_nf
  · next h =>
    rw [abs_of_nonneg (not_lt.mp h), abs_sub_comm]

variable (A : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℂ)

/-- Strict positivity of each coefficient of the reflected characteristic polynomial. -/
def strictCoeff : Prop := ∀ i, i ≤ n → 0 < (-A).charpoly.coeff i

private theorem nz (h : strictCoeff A) (hv : ∀ x : ℂ, aeval x (-A).charpoly = ∏ i, (x - v i))
    (i : Fin n) : v i ≠ 0 := by
  intro h₀
  have he := hv 0
  rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [h₀]),←eval_map_algebraMap,
    ←coeff_zero_eq_eval_zero, coeff_map] at he
  simp [(h 0 (Nat.zero_le n)).ne'] at he

theorem selected_angles (h : strictCoeff A)
    (hv : ∀ x : ℂ, aeval x (-A).charpoly = ∏ i, (x - v i))
    (S : Finset (Fin n)) (hk : 0 < S.card) (hl : S.card < n) :
    π * S.card^2 < 2 * n * ∑ i ∈ S, (π - |(-(v i)).arg|) := by
  have hn := hk.trans hl
  have hnz := nz A v h hv
  simp_rw [fun i => abs_arg_neg (v i) (hnz i),sub_sub_cancel]
  refine enumerate_on_rays (-A).charpoly (by simpa) (by simpa [strictCoeff] using h)
    (fun i => (v i).arg) (fun i => log ‖v i‖) (fun i => Complex.abs_arg_le_pi _) ?_ S hk hl
  intro x
  simpa only [fun i => ray_of_ne (v i) (hnz i)] using hv x

theorem selected_square_angles (h : strictCoeff A ∧ strictCoeff (A*A))
    (hv : ∀ x : ℂ, aeval x (-A).charpoly = ∏ i, (x - v i))
    (S : Finset (Fin n)) (hk : 0 < S.card) (hl : S.card < n) :
    π * S.card^2 < 2 * n * ∑ i ∈ S, |2*|(-(v i)).arg|-π| := by
  have hn := hk.trans hl
  have hnz := nz A v h.1 hv
  have he (i : Fin n) : |2*|(-(v i)).arg|-π| = |doubleAngle (v i).arg| := by
    rw [abs_double, abs_arg_neg _ (hnz i)]
    ring_nf
  simp_rw [he]
  refine enumerate_on_rays (-(A*A)).charpoly (by simpa) (by simpa [strictCoeff] using h.2)
    (fun i => doubleAngle (v i).arg) (fun i => 2*log ‖v i‖)
    (fun i => doubleAngle_bound _ (Complex.abs_arg_le_pi _)) ?_ S hk hl
  intro x
  simpa only [square_ray,fun i => ray_of_ne (v i) (hnz i)] using square_split A v hv x

private theorem neg_angle (z : ℂ) (hz : 0 ≤ z.re) (hne : z ≠ 0) :
    |2*|(-z).arg|-π| = 2*|(-z).arg|-π := by
  rw [abs_arg_neg z hne]
  exact abs_of_nonneg (by linarith [Complex.abs_arg_le_pi_div_two_iff.mpr hz])

private theorem pos_angle (z : ℂ) (hz : z.re < 0) :
    |2*|(-z).arg|-π| = π - 2*|(-z).arg| := by
  have hh := Complex.abs_arg_le_pi_div_two_iff.mpr
    (show 0 ≤ (-z).re by simp [hz.le])
  rw [abs_of_nonpos (by linarith : 2*|(-z).arg|-π ≤ 0)]
  ring

private theorem conjugate_abs (z : ℂ) : |(-(conj z)).arg| = |(-z).arg| := by
  rw [← map_neg, Complex.arg_conj]
  split <;> simp [*]

/-- For four unstable roots in order seven, the sum over unstable roots
has both an upper and a lower bound, and the remaining spectrum lies in
a sector of half-angle 2π/7. The enumeration uses reflected roots. -/
theorem seven (A : Matrix (Fin 7) (Fin 7) ℝ) (v : Fin 7 → ℂ)
    (h : strictCoeff A ∧ strictCoeff (A*A)) (hv : ∀ x : ℂ, aeval x (-A).charpoly = ∏ i, (x - v i))
    (hk : (Finset.univ.filter fun i => 0 ≤ (v i).re).card = 4) :
    let s := ∑ i : Fin 7 with 0 ≤ (v i).re, |(-v i).arg|
    18*π/7 < s ∧ s < 20*π/7 ∧
      ∀ i, (v i).re < 0 → |(-v i).arg| < s/2 - 8*π/7 ∧ |(-v i).arg| < 2*π/7 := by
  let S := Finset.univ.filter fun i => 0 ≤ (v i).re
  change S.card = 4 at hk
  let s := ∑ i ∈ S, |(-v i).arg|
  have hp := selected_angles A v h.1 hv S (by omega) (by omega)
  have hq := selected_square_angles A v h hv S (by omega) (by omega)
  have he : (∑ i ∈ S, |2*|(-v i).arg|-π|) = 2*s - 4*π := by
    rw [Finset.sum_congr rfl
      (fun i hi => neg_angle (v i) (Finset.mem_filter.mp (show i ∈ S from hi)).2
        (nz A v h.1 hv i)), Finset.sum_sub_distrib, Finset.sum_const,hk, nsmul_eq_mul,
        ← Finset.mul_sum]
    norm_num [s]
  rw [Finset.sum_sub_distrib, Finset.sum_const,hk,nsmul_eq_mul] at hp
  rw [he,hk] at hq
  norm_num at hp hq
  have hlo : 18*π/7 < s := by linarith only [hq]
  have hhi : s < 20*π/7 := by unfold s; linarith only [hp]
  refine ⟨hlo,hhi,?_⟩
  intro i hi
  by_cases h₀ : (v i).im = 0
  · have ha : (-v i).arg = 0 := Complex.arg_eq_zero_iff.mpr
      ⟨by simp [hi.le], by simp [h₀]⟩
    rw [ha,abs_zero]
    change (0:ℝ) < s/2 - 8*π/7 ∧ _
    constructor <;> linarith [pi_pos]
  have hz : aeval (v i) (-A).charpoly = 0 := by
    rw [hv]; exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)
  have hc := Cube.Block.conj_root A (v i) hz
  rw [hv,Finset.prod_eq_zero_iff] at hc
  obtain ⟨j,_,hj⟩ := hc
  have hj' := (sub_eq_zero.mp hj).symm
  have hj₀ : (v j).re < 0 := by simpa [hj']
  have hij : i ≠ j := by
    intro hij
    rw [← hij] at hj'
    exact h₀ (Complex.conj_eq_iff_im.mp hj'.symm)
  have hjs : j ∉ S := by simp [S,hj₀]
  have his : i ∉ insert j S := by simp [S,hij,hi]
  have hcard : (insert i (insert j S)).card = 6 := by
    rw [Finset.card_insert_of_notMem his,Finset.card_insert_of_notMem hjs,hk]
  have ht := selected_square_angles A v h hv (insert i (insert j S)) (by omega) (by omega)
  rw [hcard,Finset.sum_insert his, Finset.sum_insert hjs,he,pos_angle _ hi,
    pos_angle _ hj₀,hj',conjugate_abs] at ht
  norm_num at ht
  change |(-v i).arg| < s/2 - 8*π/7 ∧ _
  constructor <;> linarith only [ht,hhi]

end
end MF31.Angular

#print axioms MF31.Angular.seven
