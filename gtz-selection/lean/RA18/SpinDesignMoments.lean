module
public import RA18.SpinDesignScalar
@[expose] public section
/-! Selecting from weighted real projective 2-designs in dimension three. -/
noncomputable section
open Matrix Finset
namespace RA18.Spin.Design
set_option maxHeartbeats 1200000
variable {ι : Type} [Fintype ι]

abbrev V := Fin 3 → ℝ

structure IsDesign (A : Frame ι 3) (d : ι → ℝ) : Prop where
  nn : ∀ i, 0 ≤ d i
  total : ∑ i, d i = 1
  unit : ∀ i, A i ⬝ᵥ A i = 1
  second : ∀ v : V, ∑ i, d i * (A i ⬝ᵥ v)^2 = (v ⬝ᵥ v)/3
  fourth : ∀ v : V, ∑ i, d i * (A i ⬝ᵥ v)^4 = (v ⬝ᵥ v)^2/5

private lemma dot_bound {x y : V} (hx : x ⬝ᵥ x = 1) (hy : y ⬝ᵥ y = 1) :
    (x ⬝ᵥ y)^2 ≤ 1 := by
  have hn := self_nn (x - (x ⬝ᵥ y) • y)
  simp only [sub_dotProduct,dotProduct_sub,smul_dotProduct,dotProduct_smul,smul_eq_mul,
    dotProduct_comm y x,hx,hy] at hn
  linarith only [hn]

theorem minimum_pair (A : Frame ι 3) (d : ι → ℝ) (h : IsDesign A d) :
    ∃ i j, |A i ⬝ᵥ A j| ≤ 9/20 ∧ ∀ k l, |A i ⬝ᵥ A j| ≤ |A k ⬝ᵥ A l| := by
  classical
  have hu : (univ : Finset ι).Nonempty := by
    by_contra! hf
    have ht := h.total
    rw [hf,sum_empty] at ht
    norm_num at ht
  let _ : Nonempty ι := ⟨hu.choose⟩
  obtain ⟨⟨i,j⟩,_,he⟩ := exists_min_image univ (fun z : ι × ι => |A z.1 ⬝ᵥ A z.2|)
    univ_nonempty
  let p := |A i ⬝ᵥ A j|
  have hm (k l) : p ≤ |A k ⬝ᵥ A l| := he (k,l) (mem_univ _)
  refine ⟨i,j,?_,hm⟩
  have hp : 0 ≤ p := abs_nonneg _
  have hs : ∑ k, d k * (A k ⬝ᵥ A i)^2 = 1/3 := by rw [h.second,h.unit]
  have ht : ∑ k, d k * (A k ⬝ᵥ A i)^4 = 1/5 := by rw [h.fourth,h.unit,one_pow]
  have hb : (∑ k, (d k * p^2 - d k * (A k ⬝ᵥ A i)^2 * p^2)) ≤
      ∑ k, (d k * (A k ⬝ᵥ A i)^2 - d k * (A k ⬝ᵥ A i)^4) := by
    refine sum_le_sum fun k _ => ?_
    have hl := pow_le_pow_left₀ hp (hm k i) 2
    rw [sq_abs (A k ⬝ᵥ A i)] at hl
    have hh := dot_bound (h.unit k) (h.unit i)
    linarith only [mul_nonneg (h.nn k) (mul_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr hl))]
  rw [sum_sub_distrib,sum_sub_distrib,← sum_mul,← sum_mul,h.total,hs,ht] at hb
  change p ≤ 9/20
  nlinarith only [hp,hb]

theorem mixed (A : Frame ι 3) (d : ι → ℝ) (h : IsDesign A d)
    (x y : V) (hx : x ⬝ᵥ x = 1) (hy : y ⬝ᵥ y = 1) (hc : x ⬝ᵥ y = 0) :
    ∑ i, d i * (A i ⬝ᵥ x)^2 * (A i ⬝ᵥ y)^2 = 1/15 := by
  have he : 12 * (∑ i, d i * (A i ⬝ᵥ x)^2 * (A i ⬝ᵥ y)^2) =
      (∑ i, d i * (A i ⬝ᵥ (x+y))^4) + (∑ i, d i * (A i ⬝ᵥ (x-y))^4) -
      2*(∑ i, d i * (A i ⬝ᵥ x)^4) - 2*(∑ i, d i * (A i ⬝ᵥ y)^4) := by
    rw [mul_sum,mul_sum,mul_sum,← sum_add_distrib,← sum_sub_distrib,← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [dotProduct_add,dotProduct_sub]
    ring
  simp only [h.fourth] at he
  simp only [add_dotProduct,dotProduct_add,sub_dotProduct,dotProduct_sub,
    dotProduct_comm y x,hx,hy,hc] at he
  linarith only [he]

lemma bessel (x y z : V) (hx : x ⬝ᵥ x = 1) (hy : y ⬝ᵥ y = 1) (hz : z ⬝ᵥ z = 1)
    (hc : x ⬝ᵥ y = 0) : 0 ≤ 1 - (z ⬝ᵥ x)^2 - (z ⬝ᵥ y)^2 := by
  have hn := self_nn (z - (z ⬝ᵥ x) • x - (z ⬝ᵥ y) • y)
  simp only [sub_dotProduct,dotProduct_sub,smul_dotProduct,dotProduct_smul,smul_eq_mul,
    dotProduct_comm y x,dotProduct_comm x z,dotProduct_comm y z,hx,hy,hz,hc] at hn
  linarith only [hn]

theorem moments (A : Frame ι 3) (d : ι → ℝ) (h : IsDesign A d)
    (x y : V) (hx : x ⬝ᵥ x = 1) (hy : y ⬝ᵥ y = 1) (hc : x ⬝ᵥ y = 0) :
    let a := fun i => (A i ⬝ᵥ x)^2
    let b := fun i => (A i ⬝ᵥ y)^2
    let e := fun i => d i * (1-a i-b i)
    (∀ i, 0 ≤ e i) ∧ (∑ i, e i = 1/3) ∧
    (∑ i, e i * a i = 1/15) ∧ (∑ i, e i * b i = 1/15) := by
  dsimp only
  refine ⟨fun i => mul_nonneg (h.nn i) (bessel x y _ hx hy (h.unit i) hc),?_,?_,?_⟩
  · simp only [mul_sub,mul_one,sum_sub_distrib,h.total,h.second,hx,hy]
    norm_num
  · have he := mixed A d h x y hx hy hc
    calc
      _ = ∑ i, (d i * (A i ⬝ᵥ x)^2 - d i * (A i ⬝ᵥ x)^4 -
             d i * (A i ⬝ᵥ x)^2 * (A i ⬝ᵥ y)^2) := sum_congr rfl fun i _ => by ring
      _ = _ := by rw [sum_sub_distrib,sum_sub_distrib,he,h.second,h.fourth,hx]; norm_num
  · have he := mixed A d h x y hx hy hc
    calc
      _ = ∑ i, (d i * (A i ⬝ᵥ y)^2 - d i * (A i ⬝ᵥ y)^4 -
             d i * (A i ⬝ᵥ x)^2 * (A i ⬝ᵥ y)^2) := sum_congr rfl fun i _ => by ring
      _ = _ := by rw [sum_sub_distrib,sum_sub_distrib,he,h.second,h.fourth,hy]; norm_num

private lemma pick (e a b : ι → ℝ) (he : ∀ i, 0 ≤ e i)
    (ht : ∑ i, e i = 1/3) (ha : ∑ i, e i * a i = 1/15)
    (hb : ∑ i, e i * b i = 1/15)
    (c d M : ℝ) (hm : c+d = 5*M)
    (good : ι → Prop) (hn : ∃ i, 0 < e i ∧ good i)
    (hbad : ∀ i, ¬ good i → M ≤ c*a i+d*b i) :
    ∃ i, 0 < e i ∧ good i ∧ c*a i + d*b i ≤ M := by
  by_contra! hf
  have hl (i) : e i * M ≤ (e i * a i)*c + (e i * b i)*d := by
    rcases (he i).eq_or_lt with hi|hi
    · simp [← hi]
    have hs : M ≤ c*a i+d*b i := by
      by_cases h : good i
      · exact (hf i hi h).le
      exact hbad i h
    linarith only [mul_le_mul_of_nonneg_left hs hi.le]
  obtain ⟨i,hi,hg⟩ := hn
  have hs : e i * M < (e i*a i)*c+(e i*b i)*d := by
    linarith only [mul_lt_mul_of_pos_left (hf i hi hg) hi]
  have hu := sum_lt_sum (fun k (_ : k ∈ univ) => hl k) ⟨i,mem_univ i,hs⟩
  rw [sum_add_distrib,← sum_mul,← sum_mul,← sum_mul,ht,ha,hb] at hu
  linarith only [hu,hm]

theorem choose_third (e a b q r : ι → ℝ) (he : ∀ i, 0 ≤ e i)
    (ht : ∑ i, e i = 1/3) (ha : ∑ i, e i * a i = 1/15)
    (hb : ∑ i, e i * b i = 1/15)
    (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 9/20)
    (hq : ∀ i, p ≤ |q i|) (hr : ∀ i, p ≤ |r i|)
    (ha0 : ∀ i, 0 ≤ a i) (hb0 : ∀ i, 0 ≤ b i)
    (ha' : ∀ i, (q i+r i)^2 = 2*(1+p)*a i) (hb' : ∀ i, (q i-r i)^2 = 2*(1-p)*b i) :
    ∃ i, 0 < e i ∧ plus p * a i + minus p * b i ≤ 4/9-p^2 := by
  obtain ⟨j,hj⟩ : ∃ j, 0 < e j * a j := by
    by_contra! hf
    have hs := sum_nonpos (s := univ) (fun j _ => hf j)
    linarith only [hs,ha]
  have hej : 0 < e j := pos_of_mul_pos_left hj (ha0 j)
  have haj : 0 < a j := pos_of_mul_pos_right hj (he j)
  rcases le_total p (1/3) with h|h
  · obtain ⟨i,hi,_,hs⟩ := pick e a b he ht ha hb (plus p) (minus p)
      ((plus p + minus p)/5) (by ring) (fun _ => True)
      ⟨j,hej,trivial⟩ (by simp)
    exact ⟨i,hi,easy p _ _ hp h hs⟩
  have hbad (i) (hu : ¬ 0 < a i) : 2*p^2 ≤ (10*p^2+p-1)*a i + (1-p)*b i := by
    have hz := le_antisymm (le_of_not_gt hu) (ha0 i)
    rw [hz]
    have hs := ha' i
    rw [hz,mul_zero] at hs
    have hr' : r i = -q i := by linarith only [sq_eq_zero_iff.mp hs]
    have h₁ := hb' i
    rw [hr'] at h₁
    have h₂ := pow_le_pow_left₀ hp (hq i) 2
    rw [sq_abs] at h₂
    linarith only [h₁,h₂]
  obtain ⟨i,hi,hi',hs⟩ := pick e a b he ht ha hb (10*p^2+p-1) (1-p)
    (2*p^2) (by ring) (fun i => 0 < a i) ⟨j,hej,haj⟩ hbad
  exact ⟨i,hi,hard p _ _ _ _ h hp' (hq i) (hr i) (ha' i) (hb' i) hi' (hb0 i) hs⟩

#print axioms minimum_pair
#print axioms choose_third
end RA18.Spin.Design
