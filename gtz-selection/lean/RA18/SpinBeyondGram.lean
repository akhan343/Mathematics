module
public import RA18.SpinBeyondRange
@[expose] public section
/-! Stability of individual Gram entries for six Lewis-normalized rows. -/
noncomputable section
open Matrix Finset
namespace RA18.Fourth.Spin.Sharp
set_option maxHeartbeats 1800000
variable {ι : Type} [Fintype ι]

private lemma contraction {κ : Type} [Fintype κ] (V : ι → κ → ℝ) (d : ι → ℝ) (x : κ → ℝ) :
    x ⬝ᵥ (Matrix.of (fun j k => ∑ i, d i * V i j * V i k) *ᵥ x) =
      ∑ i, d i * (V i ⬝ᵥ x)^2 := by
  have aux (j : κ) :
      ∑ k, (∑ i, d i * V i j * V i k) * x k = ∑ i, d i * V i j * (V i ⬝ᵥ x) := by
    simp only [dotProduct,mul_sum,sum_mul,mul_assoc]
    rw [sum_comm]
  change (∑ j, x j * ∑ k, (∑ i, d i * V i j * V i k) * x k) = _
  simp only [aux,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  conv_rhs => rw [sq,← mul_assoc]; lhs; rhs; unfold dotProduct
  rw [mul_sum,sum_mul]
  refine sum_congr rfl fun j _ => ?_
  ring


theorem square_total (A : Frame ι 3) (d : ι → ℝ) (hb : Balanced A d) :
    ∑ i, d i * (A i ⬝ᵥ A i)^2 = 9 := by
  calc
    _ = ∑ j, ∑ i, d i * (A i ⬝ᵥ A i) * A i j * A i j := by
      rw [sum_comm (s := (univ : Finset J))]
      refine sum_congr rfl fun i _ => ?_
      conv_lhs => rw [sq,← mul_assoc]; rhs; unfold dotProduct
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm
    _ = 9 := by
      have he (j : J) : ∑ i, d i * (A i ⬝ᵥ A i) * A i j * A i j = 3 := by
        simpa using hb j j
      simp_rw [he]
      norm_num

theorem gram_energy (A : Frame ι 3) (d : ι → ℝ) (hb : Balanced A d) (v : J → ℝ) :
    ∑ i, d i * (A i ⬝ᵥ A i) * (A i ⬝ᵥ v)^2 = 3*(v ⬝ᵥ v) := by
  let w := fun i => d i * (A i ⬝ᵥ A i)
  have he : Matrix.of (fun j k => ∑ i, w i * A i j * A i k) = (3:ℝ) • (1 : Mat) := by
    ext j k
    unfold w
    rw [of_apply,hb,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul]
    split <;> norm_num
  rw [← contraction A w v,he,smul_mulVec,one_mulVec,dotProduct_smul,smul_eq_mul]

private theorem trace_square (X : Op) (hx : Normal X) :
    trace (X*X) = var X + 81/5 := by
  obtain ⟨a,b,c,d,e,f,g,h,i,rfl⟩ := hx.exists_form
  simp [var,Fintype.sum_prod_type,Fin.sum_univ_three,XForm,ixnum,
    E,flat,sqr,trace,Matrix.mul_apply,Matrix.one_apply]
  ring

theorem quartic_total (A : Frame ι 3) (d : ι → ℝ) (hb : Balanced A d) :
    ∑ i, d i * (∑ j, d j * (A j ⬝ᵥ A i)^4) = var (T A d) + 81/5 := by
  rw [← trace_square _ (T_normal A d hb)]
  conv_rhs => arg 1; rhs; rw [T_sum]
  rw [Matrix.mul_sum,Matrix.trace_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul]
  change _ = d i * trace (T A d * vecMulVec (vv (A i)) (vv (A i)))
  rw [Matrix.mul_vecMulVec,Matrix.trace_vecMulVec,dotProduct_comm]
  have hv (j) : (vv (A j) ⬝ᵥ vv (A i))^2 = (A j ⬝ᵥ A i)^4 := by
    simp [dotProduct,Fintype.sum_prod_type,Fin.sum_univ_three,vv]
    ring
  simp_rw [← hv,← contraction (fun j => vv (A j)) d (vv (A i))]
  rfl

private theorem centered (A : Frame ι 3) (d : ι → ℝ) (hb : Balanced A d) :
    ∑ i, ∑ j, d i*d j*((A j ⬝ᵥ A i)^2 - (A i ⬝ᵥ A i)*(A j ⬝ᵥ A j)/5)^2 =
    var (T A d) + 216/25 := by
  have hi (i : ι) :
      ∑ j, d i*d j*((A j ⬝ᵥ A i)^2 - (A i ⬝ᵥ A i)*(A j ⬝ᵥ A j)/5)^2 =
      d i * (∑ j, d j*(A j ⬝ᵥ A i)^4) - d i*(A i ⬝ᵥ A i)^2*(21/25) := by
    calc
      _ = ∑ j, (d i*(d j*(A j ⬝ᵥ A i)^4) -
          (2/5*d i*(A i ⬝ᵥ A i)) * (d j*(A j ⬝ᵥ A j)*(A j ⬝ᵥ A i)^2) +
          (1/25*d i*(A i ⬝ᵥ A i)^2) * (d j*(A j ⬝ᵥ A j)^2)) :=
        sum_congr rfl fun j _ => by ring
      _ = _ := by
        rw [sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum,← mul_sum,
          gram_energy A d hb,square_total A d hb]
        ring
  simp_rw [hi]
  rw [sum_sub_distrib,← sum_mul,square_total A d hb,quartic_total A d hb]
  ring

theorem gram_error [DecidableEq ι] (A : Frame ι 3) (d : ι → ℝ) (hb : Balanced A d)
    (h6 : Fintype.card ι = 6) :
    ∑ i, ∑ j, (if i = j then (4/5*d i*(A i ⬝ᵥ A i)^2 - 6/5)^2 else
      d i*d j*((A j ⬝ᵥ A i)^2 - (A i ⬝ᵥ A i)*(A j ⬝ᵥ A j)/5)^2) =
    var (T A d) := by
  calc
    _ = ∑ i, ∑ j, (d i*d j*((A j ⬝ᵥ A i)^2 - (A i ⬝ᵥ A i)*(A j ⬝ᵥ A j)/5)^2 -
          if i = j then d i*(A i ⬝ᵥ A i)^2*(48/25) - 36/25 else 0) := by
        refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
        by_cases h : i = j
        · subst j
          simp only [ite_true]
          ring
        · simp [h]
    _ = _ := by
      simp only [sum_sub_distrib,sum_ite_eq,mem_univ,ite_true]
      rw [centered A d hb,← sum_mul,square_total A d hb]
      norm_num [h6]

private theorem length_error (A : Frame ι 3) (d : ι → ℝ) (hd : ∀ i, 0 < d i)
    (hs : ∑ i, d i = 1) (hb : Balanced A d) (hx : 1 - xx (R A d) ≤ 1/7000) :
    ∑ i, d i * ((A i ⬝ᵥ A i)-3)^2 ≤ 18/7000 := by
  have ht : (R A d).trace = ∑ i, d i * (A i ⬝ᵥ A i) := by
    simp only [R,trace,diag_apply,of_apply,dotProduct,mul_sum,mul_assoc]
    rw [sum_comm]
  have ha : 0 ≤ (R A d).trace := by
    rw [ht]
    exact sum_nonneg fun i _ => mul_nonneg (hd i).le
      (sum_nonneg fun j _ => mul_self_nonneg _)
  have h₁ : 3 - 3/7000 ≤ ∑ i, d i * (A i ⬝ᵥ A i) := by
    unfold xx mean at hx
    rw [← ht]
    nlinarith only [ha,hx]
  simp only [sub_sq,mul_add,mul_sub,sum_add_distrib,sum_sub_distrib,
    show ∀ i, d i * (2 * (A i ⬝ᵥ A i) * 3) = d i * (A i ⬝ᵥ A i) * 6 from fun i => by ring,
    ← sum_mul,square_total A d hb,hs]
  linarith only [h₁]

private lemma diagonals (g d : ℝ) (hd : 0 < d)
    (hc : d * (g-3)^2 ≤ 18/7000)
    (he : (4/5*d*g^2 - 6/5)^2 ≤ 1/800) :
    57/20 ≤ g ∧ g ≤ 63/20 ∧ 7/50 ≤ d := by
  have hw : 7/5 ≤ d*g^2 := by nlinarith only [he,sq_nonneg (4/5*d*g^2 - 57/50)]
  have ht : 7/5*(g-3)^2 ≤ 18/7000*g^2 := by
    linarith only [mul_le_mul_of_nonneg_right hw (sq_nonneg (g-3)),
      mul_le_mul_of_nonneg_right hc (sq_nonneg g)]
  have h₁ : 57/20 ≤ g := by nlinarith only [ht,sq_nonneg (g-57/20)]
  have h₂ : g ≤ 63/20 := by nlinarith only [ht,sq_nonneg (g-63/20)]
  refine ⟨h₁,h₂,?_⟩
  have hg : g^2 ≤ (63/20)^2 := pow_le_pow_left₀ (by linarith only [h₁]) h₂ _
  linarith only [hw,mul_le_mul_of_nonneg_left hg hd.le]

private lemma offdiagonals (g h d e p : ℝ)
    (h₁ : 57/20 ≤ g ∧ g ≤ 63/20 ∧ 7/50 ≤ d)
    (h₂ : 57/20 ≤ h ∧ h ≤ 63/20 ∧ 7/50 ≤ e)
    (hc : d*e*(p^2-g*h/5)^2 ≤ 1/800) :
    11/10 ≤ |p| ∧ |p| ≤ 8/5 := by
  have hd : (7/50:ℝ)*(7/50) ≤ d*e :=
    mul_le_mul h₁.2.2 h₂.2.2 (by norm_num) (by linarith only [h₁.2.2])
  have ht : (p^2-g*h/5)^2 ≤ (13/50)^2 := by
    linarith only [hc,mul_le_mul_of_nonneg_right hd (sq_nonneg (p^2-g*h/5))]
  have he : |p^2-g*h/5| ≤ 13/50 := by
    nlinarith only [ht,sq_abs (p^2-g*h/5),abs_nonneg (p^2-g*h/5)]
  have hlo := mul_le_mul h₁.1 h₂.1 (by norm_num) (show 0 ≤ g by linarith only [h₁.1])
  have hhi := mul_le_mul h₁.2.1 h₂.2.1 (by linarith only [h₂.1]) (by norm_num)
  constructor
  · nlinarith only [hlo,(abs_le.mp he).1,sq_abs p,abs_nonneg p]
  · nlinarith only [hhi,(abs_le.mp he).2,sq_abs p,abs_nonneg p]

theorem entry_bounds (A : Frame ι 3) (d : ι → ℝ) (hd : ∀ i, 0 < d i)
    (hs : ∑ i, d i = 1) (hb : Balanced A d) (h6 : Fintype.card ι = 6)
    (hx : 1 - xx (R A d) ≤ 1/7000) (hv : var (T A d) ≤ 1/800) :
    (∀ i, 57/20 ≤ A i ⬝ᵥ A i) ∧
    ∀ i j, i ≠ j → 11/10 ≤ |A i ⬝ᵥ A j| ∧ |A i ⬝ᵥ A j| ≤ 8/5 := by
  classical
  let f := fun i j => if i = j then (4/5*d i*(A i ⬝ᵥ A i)^2 - 6/5)^2 else
      d i*d j*((A j ⬝ᵥ A i)^2 - (A i ⬝ᵥ A i)*(A j ⬝ᵥ A j)/5)^2
  have hn (i j : ι) : 0 ≤ f i j := by
    dsimp [f]
    split
    · exact sq_nonneg _
    · exact mul_nonneg (mul_nonneg (hd i).le (hd j).le) (sq_nonneg _)
  have he (i j : ι) : f i j ≤ 1/800 := calc
    _ ≤ ∑ k, f i k := single_le_sum (fun k _ => hn i k) (mem_univ j)
    _ ≤ ∑ l, ∑ k, f l k :=
      single_le_sum (fun l _ => sum_nonneg (fun k _ => hn l k)) (mem_univ i)
    _ ≤ _ := (gram_error A d hb h6).le.trans hv
  have hg (i : ι) := diagonals (A i ⬝ᵥ A i) (d i) (hd i)
    ((single_le_sum (fun k _ => mul_nonneg (hd k).le (sq_nonneg ((A k ⬝ᵥ A k)-3)))
      (mem_univ i)).trans (length_error A d hd hs hb hx)) (by simpa [f] using he i i)
  refine ⟨fun i => (hg i).1,?_⟩
  intro i j hij
  exact offdiagonals _ _ _ _ _ (hg j) (hg i) (by simpa [f,hij.symm] using he j i)

#print axioms gram_error
#print axioms entry_bounds
end RA18.Fourth.Spin.Sharp
