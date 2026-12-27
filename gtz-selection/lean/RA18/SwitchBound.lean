module
public import RA18.SwitchForm
@[expose] public section
/-! The second variation is an exact rational identity and a sum of
nonnegative squares. No approximation to a small eigenvalue is needed. -/
open Matrix Finset Filter Topology
open scoped Classical
noncomputable section
namespace RA18.Contact
variable {n r : ℕ} {A : Frame (Fin n) r} {w : Fin n → ℝ}

namespace Switch
variable {T U : Finset (Fin n)} {u b v d : Fin n → ℝ} {l t : ℝ}

def direction (b v : Fin n → ℝ) (l : ℝ) := v - l • b
def moved (u b v : Fin n → ℝ) (l t : ℝ) := u + t • direction b v l

def slope (T U : Finset (Fin n)) (w u b v d : Fin n → ℝ) (l : ℝ) :=
  (∑ i, 2 * sign T i * u i * (v i-l*b i)) +
    (∑ i ∈ U \ T, d i * (u i/w i)^2) +
    ∑ i ∈ T \ U, (2*l*b i*(u i/(1-w i)) - d i*(u i/(1-w i))^2)

lemma balance_bound (hb : balance T b ≤ 0) (hv : ∀ i ∈ T, v i = 0)
    (ho : ∑ i, b i * v i = 0) (u : Fin n → ℝ) (l t : ℝ) :
    balance T (moved u b v l t) ≤ balance T u +
      t * (∑ i, 2 * sign T i * u i * (v i-l*b i)) - t^2 * magnitude v := by
  have he : balance T (moved u b v l t) = balance T u +
      t * (∑ i, 2 * sign T i * u i * (v i-l*b i)) - t^2 * magnitude v +
      t^2*l^2 * balance T b + 2*t^2*l * (∑ i, b i*v i) := by
    simp only [balance,magnitude,moved,direction,Pi.add_apply,Pi.sub_apply,
      Pi.smul_apply,smul_eq_mul,mul_sum,← sum_add_distrib,← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ T
    · rw [hv i hi]; ring
    simp only [sign,ite_eq_right hi]; ring
  rw [he,ho,mul_zero,add_zero]
  exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (sq_nonneg _) (sq_nonneg _)) hb)

lemma fraction (u v w d t : ℝ) (h0 : 0 < w) (h1 : 0 < w - t*d) :
    u^2/w - t*(2*v*(u/w) - d*(u/w)^2) ≤ (u-t*v)^2/(w-t*d) := by
  have h : (u-t*v)^2/(w-t*d) - (u^2/w - t*(2*v*(u/w) - d*(u/w)^2)) =
      (t*(v-d*(u/w)))^2 / (w-t*d) := by field_simp; ring
  exact sub_nonneg.mp (h.symm ▸ div_nonneg (sq_nonneg _) h1.le)

lemma score_bound (hw : Valid w) (ht : Valid (step w d t)) (hb : balance T b ≤ 0)
    (hv : ∀ i ∈ T, v i = 0) (ho : ∑ i, b i * v i = 0)
    (hy : ∀ i ∈ U \ T, v i-l*b i = d i*(u i/w i)) :
    score T U (step w d t) (moved u b v l t) ≤ score T U w u +
      t * slope T U w u b v d l - t^2 * magnitude v := by
  have h1 : (∑ i ∈ U \ T, (moved u b v l t i)^2/step w d t i) =
      (∑ i ∈ U \ T, (u i)^2/w i) + t*(∑ i ∈ U \ T, d i*(u i/w i)^2) := by
    rw [mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    have h0 := (hw i).1
    have h2 := (ht i).1
    simp only [moved,direction,step,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,
      smul_eq_mul,hy i hi] at h2 ⊢
    field_simp
  have h2 : (∑ i ∈ T \ U, (u i)^2/(1-w i)) -
      t*(∑ i ∈ T \ U, (2*l*b i*(u i/(1-w i)) - d i*(u i/(1-w i))^2)) ≤
      ∑ i ∈ T \ U, (moved u b v l t i)^2/(1-step w d t i) := by
    rw [mul_sum,← sum_sub_distrib]
    refine sum_le_sum fun i hi => ?_
    have h0 := sub_pos.mpr (hw i).2
    have h3 := sub_pos.mpr (ht i).2
    simp only [moved,direction,step,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,
      smul_eq_mul,hv i (mem_sdiff.mp hi).1] at h3 ⊢
    rw [sub_add_eq_sub_sub] at h3 ⊢
    convert fraction (u i) (l*b i) (1-w i) (d i) t h0 h3 using 1 <;> ring
  unfold score slope
  rw [h1]
  linarith only [balance_bound hb hv ho u l t,h2]

lemma moved_vec {B V : Frame (Fin n) r} (x z : Fin r → ℝ) (l t : ℝ)
    (hz : V *ᵥ z = 0) :
    (B + t • V) *ᵥ (x - (t*l) • z) =
      moved (B *ᵥ x) (B *ᵥ z) (V *ᵥ x) l t := by
  rw [add_mulVec,smul_mulVec,mulVec_sub,mulVec_sub,mulVec_smul,mulVec_smul,hz,smul_zero,
    sub_zero,moved,direction,smul_sub,smul_smul]
  abel
end Switch
end RA18.Contact
