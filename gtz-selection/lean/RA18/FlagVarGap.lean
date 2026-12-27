module
public import RA18.FlagVarPairs
@[expose] public section

/-! A finite inequality for Gram minors and incidence sums. -/
noncomputable section
open Matrix Finset
namespace RA18.Volume.FlagVar

private theorem triangle (a b c d : ℝ) (ha : 0 ≤ a) :
    a*|b-c| ≤ |a*b-d| + |d-a*c| := by
  rw [← abs_of_nonneg ha,← abs_mul,mul_sub,abs_of_nonneg ha]
  exact abs_sub_le _ _ _

private theorem first (a b z p H : ℝ) (ha : 0 ≤ a) (hp : 0 ≤ p) :
    a * |b-20*z*p| ≤ |a*b-20*(H*p)| + 20*|H-a*z| *p := by
  refine (triangle _ _ _ (20*(H*p)) ha).trans ?_
  apply add_le_add le_rfl
  rw [show 20*(H*p)-a*(20*z*p) = 20*(H-a*z)*p by ring,abs_mul,abs_mul,
    abs_of_nonneg hp,abs_of_pos (by norm_num : (0:ℝ) < 20)]

private theorem second (a b z p q H t : ℝ) (ha : 0 ≤ a) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (ht : |1-t| ≤ 2) :
    a * |b-380*z*(p*q*(1-t))| ≤ |a*b-380*(H*p*(H*q)*(1-t))| +
      760*|H^2-a*z| *p*q := by
  refine (triangle _ _ _ (380*(H*p*(H*q)*(1-t))) ha).trans ?_
  apply add_le_add le_rfl
  rw [show 380*(H*p*(H*q)*(1-t))-a*(380*z*(p*q*(1-t))) =
    (380*(H^2-a*z)*p*q)*(1-t) by ring,abs_mul,abs_mul,abs_mul,abs_mul,
    abs_of_nonneg hp,abs_of_nonneg hq,abs_of_pos (by norm_num : (0:ℝ) < 380)]
  have he := mul_le_mul_of_nonneg_left ht
    (show 0 ≤ 380*|H^2-a*z| *p*q by positivity)
  linarith only [he]

variable {ι : Type} [Fintype ι] [DecidableEq ι] {r : ℕ}

theorem finite_gap (A : Frame ι r)
    (hfull : ∃ S ∈ powersetCard r univ, 0 < (rowGram A S).det) (hk : 20 ≤ r)
    (hh : 0 < ej A 1) :
    moment A 20 * scalarGap (moment A 1) (moment A 2) (moment A 3) (moment A 4) ≤
      80*(defect A 1 19 + |moment A 1-moment A 20|) +
      152*defect A 2 18 + 76*|moment A 1^2-moment A 20| := by
  let p := prob A
  obtain ⟨u,hu,he,ht⟩ := normalized A (by omega)
  have hn (i) : 0 ≤ p i := div_nonneg (d_nn A i) hh.le
  have hp : ∑ i, p i = 1 := prob_sum A hh
  have hd (i) : ej A 1 * p i = d A i := mul_div_cancel₀ _ hh.ne'
  let B := powersetCard 20 (univ : Finset ι)
  let m := fun S => (rowGram A S).det
  let f := oneMass B m
  let g := fun i j => if i = j then 0 else twoMass B m i j
  let a := (Nat.factorial 20:ℝ)^2
  have ha : 0 ≤ a := sq_nonneg _
  have h1 : a * (∑ i, |f i - 20*ej A 20*p i|) ≤
      20*defect A 1 19 + 20*|ej A 1-moment A 20| := by
    rw [defect_one,← mul_one (20*|ej A 1-moment A 20|),← hp]
    simp only [Finset.mul_sum,← Finset.sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    have hfirst := first a (f i) (ej A 20) (p i) (ej A 1) ha (hn i)
    rw [hd] at hfirst
    exact hfirst
  have h2 : a * (∑ i, ∑ j, |g i j - 380*ej A 20*(p i*p j*(1-test u i j))|) ≤
      1520*defect A 2 18 + 760*|ej A 1^2-moment A 20| := by
    rw [defect_two,show 760*|ej A 1^2-moment A 20| =
      ∑ i, ∑ j, 760*|ej A 1^2-moment A 20| *p i*p j by
        simp only [← Finset.mul_sum,hp,mul_one]]
    simp only [Finset.mul_sum,← Finset.sum_add_distrib]
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    have hab : |1-test u i j| ≤ 2 := by
      have h : (u i ⬝ᵥ u j)^2 ≤ (u i ⬝ᵥ u i)*(u j ⬝ᵥ u j) := by
        simpa only [dotProduct,sq] using sum_mul_sq_le_sq_mul_sq univ (u i) (u j)
      rw [hu i,hu j] at h
      unfold test
      exact abs_le.mpr ⟨by linarith,by linarith only [sq_nonneg (u i ⬝ᵥ u j)]⟩
    have hh' := second a (g i j) (ej A 20) (p i) (p j) (ej A 1) _ ha (hn i) (hn j) hab
    rw [hd,hd,ht,show 380*(2*dbl A i j) = 760*dbl A i j by ring] at hh'
    exact hh'
  have h := discrepancy A hfull hk p u hn hp hu
  change ej A 20 * gap (cov (prob A) u) ≤ 4*(∑ i, |f i-20*ej A 20*p i|) +
    (∑ i, ∑ j, |g i j-380*ej A 20*(p i*p j*(1-test u i j))|) / 10 at h
  rw [he,scalarGap_eq A hh] at h
  have hh1 : moment A 1 = ej A 1 := by norm_num [moment,Nat.factorial]
  have hh2 : moment A 2 = 4*ej A 2 := by norm_num [moment,Nat.factorial]
  have hh3 : moment A 3 = 36*ej A 3 := by norm_num [moment,Nat.factorial]
  have hh4 : moment A 4 = 576*ej A 4 := by norm_num [moment,Nat.factorial]
  rw [hh1,hh2,hh3,hh4,show moment A 20 = a*ej A 20 from rfl]
  change _ ≤ _ + 20*|ej A 1-a*ej A 20| at h1
  change _ ≤ _ + 760*|ej A 1^2-a*ej A 20| at h2
  linear_combination 4*h1 + h2/10 + a*h

#print axioms finite_gap
end RA18.Volume.FlagVar
