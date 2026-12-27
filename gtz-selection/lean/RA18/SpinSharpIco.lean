module
public import RA18.SpinSharpNear
public import RA18.MomentBounds
@[expose] public section
/-! Six-row rigidity in the equality case of the sharp volume test. -/
noncomputable section
open Matrix Finset
namespace RA18.Fourth.Spin.Sharp
set_option maxHeartbeats 2800000
variable {ι : Type} [Fintype ι]

lemma tensor_of_zero (X : Op) (hx : Normal X) (hv : var X = 0) :
    X = Icosa.tensor := by
  have he : var X = ∑ i, ∑ j, ((X-Icosa.tensor) i j)^2 := by
    obtain ⟨a,b,c,d,e,f,g,h,i,rfl⟩ := hx.exists_form
    simp [var,Icosa.tensor,Fintype.sum_prod_type,Fin.sum_univ_three,XForm,ixnum,
      E,flat,sqr,trace,Matrix.mul_apply,Matrix.one_apply]
    ring
  have h₀ := he.symm.trans hv
  have h₁ (i : Ix) : ∑ j, ((X-Icosa.tensor) i j)^2 = 0 :=
    (sum_eq_zero_iff_of_nonneg (fun _ _ => sum_nonneg (fun _ _ => sq_nonneg _))).mp
      h₀ i (mem_univ _)
  ext i j
  have h₂ := (sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp (h₁ i) j (mem_univ _)
  simpa [sub_eq_zero] using h₂

lemma lengths (A : Frame ι 3) (d : ι → ℝ) (hd : ∀ i, 0 < d i)
    (hs : ∑ i, d i = 1) (hb : Balanced A d) (hx : xx (R A d) = 1) :
    (∀ i, A i ⬝ᵥ A i = 3) ∧ R A d = 1 := by
  have ht : (R A d).trace = ∑ i, d i * (A i ⬝ᵥ A i) := by
    simp only [R,trace,diag_apply,of_apply,dotProduct,mul_sum,mul_assoc]
    rw [sum_comm]
  have ha : 0 ≤ (R A d).trace := by
    rw [ht]
    exact sum_nonneg fun i _ => mul_nonneg (hd i).le
      (sum_nonneg fun j _ => mul_self_nonneg _)
  have h₁ : ∑ i, d i * (A i ⬝ᵥ A i) = 3 := by
    unfold xx mean at hx
    rw [← ht]
    nlinarith only [ha,hx]
  have h₂ : ∑ i, d i * (A i ⬝ᵥ A i)^2 = 9 := by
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
  have he : ∑ i, d i * ((A i ⬝ᵥ A i)-3)^2 = 0 := by
    simp only [sub_sq,mul_add,mul_sub,sum_add_distrib,sum_sub_distrib,
      show ∀ i, d i * (2 * (A i ⬝ᵥ A i) * 3) = d i * (A i ⬝ᵥ A i) * 6 from fun i => by ring,
      ← sum_mul,h₁,h₂,hs]
    norm_num
  have hl (i : ι) : A i ⬝ᵥ A i = 3 := by
    have e := (sum_eq_zero_iff_of_nonneg (fun j _ => mul_nonneg (hd j).le (sq_nonneg _))).mp
      he i (mem_univ _)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp e).resolve_left (hd i).ne'))
  refine ⟨hl,?_⟩
  ext j k
  have hf := hb j k
  simp_rw [hl,show ∀ i, d i * 3 * A i j * A i k = 3 * (d i * A i j * A i k)
    from fun i => by ring,← mul_sum] at hf
  rw [R,of_apply,Matrix.one_apply]
  by_cases h : j = k <;> simp [h] at hf ⊢ <;> linarith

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

theorem equiangular (A : Frame ι 3) (d : ι → ℝ) (hd : ∀ i, 0 < d i)
    (hs : ∑ i, d i = 1) (hl : ∀ i, A i ⬝ᵥ A i = 3) (hr : R A d = 1)
    (ht : T A d = Icosa.tensor) (h6 : Fintype.card ι = 6) :
    (∀ i, d i = 1/6) ∧ ∀ i j, i ≠ j → (A i ⬝ᵥ A j)^2 = 9/5 := by
  classical
  have e₁ (i) : ∑ j, d j * (A j ⬝ᵥ A i)^2 = 3 := by
    rw [← contraction A d (A i),← hl i]
    change A i ⬝ᵥ R A d *ᵥ A i = _
    rw [hr,one_mulVec]
  have e₂ (i) : ∑ j, d j * (A j ⬝ᵥ A i)^4 = 81/5 := by
    have hv (j) : (vv (A j) ⬝ᵥ vv (A i))^2 = (A j ⬝ᵥ A i)^4 := by
      simp [dotProduct,Fintype.sum_prod_type,Fin.sum_univ_three,vv]
      ring
    simp_rw [← hv,← contraction (fun j => vv (A j)) d (vv (A i))]
    change vv (A i) ⬝ᵥ T A d *ᵥ vv (A i) = _
    rw [ht]
    have e : vv (A i) ⬝ᵥ Icosa.tensor *ᵥ vv (A i) = (9/5)*(A i ⬝ᵥ A i)^2 := by
      simp [Icosa.tensor,XForm,ixnum,dotProduct,mulVec,Fintype.sum_prod_type,
        Fin.sum_univ_three,vv]
      ring
    rw [e,hl]; norm_num
  let f := fun i j => d j * ((A j ⬝ᵥ A i)^2 - 9/5)^2
  have nn (i j : ι) : 0 ≤ f i j := mul_nonneg (hd j).le (sq_nonneg _)
  have e₃ (i) : ∑ j, f i j = 216/25 := by
    calc
      _ = ∑ j, (d j*(A j ⬝ᵥ A i)^4 - d j*(A j ⬝ᵥ A i)^2*(18/5) + d j*(81/25)) :=
        sum_congr rfl fun j _ => by unfold f; ring
      _ = _ := by rw [sum_add_distrib,sum_sub_distrib,← sum_mul,← sum_mul,e₁,e₂,hs]; norm_num
  have le (i) : d i ≤ 1/6 := by
    have he := (single_le_sum (fun j _ => nn i j) (mem_univ i)).trans_eq (e₃ i)
    unfold f at he
    rw [hl] at he
    linarith
  have eq (i) : d i = 1/6 := by
    by_contra hn
    have z := sum_lt_sum (fun j (_ : j ∈ (univ : Finset ι)) => le j)
      ⟨i,mem_univ _,lt_of_le_of_ne (le i) hn⟩
    norm_num [hs,h6] at z
  refine ⟨eq,?_⟩
  intro i j h
  have e : ∑ k ∈ univ.erase j, f j k = 0 := by
    rw [sum_erase_eq_sub (mem_univ j),e₃]
    norm_num [f,eq,hl]
  have g := (sum_eq_zero_iff_of_nonneg (fun k _ => nn j k)).mp e i
    (mem_erase.mpr ⟨h,mem_univ _⟩)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp g).resolve_left (hd i).ne'))

#print axioms equiangular

end RA18.Fourth.Spin.Sharp
