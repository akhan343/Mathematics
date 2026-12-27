module
public import RA18.Flags
@[expose] public section

/-! Partial row volumes and single-coordinate summation. -/
noncomputable section
open Finset Matrix
namespace RA18.Volume.Flags
variable {ι : Type} [Fintype ι] [DecidableEq ι] {r : ℕ}

def vol (A : Frame ι r) (J : Finset ι) : ℝ := (rowGram A J).det

omit [Fintype ι] in
lemma vol_at_zero (A : Frame ι r) {i : ι} (hi : A i = 0)
    {S : Finset ι} (hS : i ∈ S) : vol A S = 0 := by
  apply Matrix.det_eq_zero_of_row_eq_zero (⟨i,hS⟩ : S)
  intro j
  simp [rowGram,Matrix.mul_apply,show ∀ k, A i k = 0 from fun k => congrFun hi k]

lemma vol_extend (A : Frame ι r) (d : ι → ℝ) (hd : ∀ i, 0 < d i)
    (ha : isotropic A d) (J : Finset ι) :
    ∑ i, (if i ∈ J then 0 else d i * vol A (insert i J)) =
      ((r - J.card : ℕ) : ℝ) * vol A J := by
  have hp : 0 < ∏ i ∈ J, d i := prod_pos fun i _ => hd i
  apply mul_left_cancel₀ hp.ne'
  rw [mul_left_comm (∏ i ∈ J, d i) _ (vol A J),vol,← pmass_marginal A d ha J,mul_sum]
  have h (i : ι) : (∏ j ∈ J, d j) * (if i ∈ J then 0 else d i * vol A (insert i J)) =
      ∑ S ∈ powersetCard r univ,
        (if J ⊆ S then (if i ∈ S \ J then pmass A d S else 0) else 0) := by
    by_cases hi : i ∈ J
    · simp [hi]
    rw [ite_eq_right hi,← mul_assoc,mul_comm (∏ j ∈ J, d j),← prod_insert hi,
      vol,← pmass_marginal A d ha (insert i J),sum_filter]
    apply sum_congr rfl
    intro S _
    by_cases hs : J ⊆ S <;> simp [insert_subset_iff,hi,hs]
  simp only [h]
  rw [sum_comm,sum_filter,mul_sum]
  apply sum_congr rfl
  intro S hs
  by_cases hj : J ⊆ S
  · simp only [ite_eq_left hj,← sum_filter]
    rw [show univ.filter (fun i => i ∈ S \ J) = S \ J by ext; simp]
    rw [sum_const,nsmul_eq_mul,card_sdiff_of_subset hj,(mem_powersetCard.mp hs).2]
  simp [hj]

variable {τ : Type} [Fintype τ] [DecidableEq τ]

def density (w : ι → ℝ) (x : τ → ι) := ∏ i, w (x i)

def avg (w : ι → ℝ) (j : τ) (f : (τ → ι) → ℝ) (x : τ → ι) : ℝ :=
  ∑ a, w a * f (Function.update x j a)

private def exch (ι τ : Type) [DecidableEq τ] (j : τ) :
    ((τ → ι) × ι) ≃ ((τ → ι) × ι) where
  toFun p := (Function.update p.1 j p.2,p.1 j)
  invFun p := (Function.update p.1 j p.2,p.1 j)
  left_inv p := by simp
  right_inv p := by simp

omit [Fintype ι] [DecidableEq ι] in
private lemma dens_exch (w : ι → ℝ) (j : τ) (x : τ → ι) (a : ι) :
    density w (Function.update x j a) * w (x j) = density w x * w a := by
  unfold density
  rw [← prod_erase_mul _ _ (mem_univ j),← prod_erase_mul univ (fun i => w (x i)) (mem_univ j),
    Function.update_self]
  have he : (∏ i ∈ univ.erase j, w (Function.update x j a i)) =
      ∏ i ∈ univ.erase j, w (x i) := by
    apply prod_congr rfl
    intro i hi
    simp [(mem_erase.mp hi).1]
  rw [he]
  ring

omit [DecidableEq ι] in
lemma avg_symm (w : ι → ℝ) (j : τ) (f g : (τ → ι) → ℝ) :
    bracket (density w) (avg w j f) g = bracket (density w) f (avg w j g) := by
  let F (p : (τ → ι) × ι) :=
    density w p.1 * (w p.2 * f (Function.update p.1 j p.2) * g p.1)
  let G (p : (τ → ι) × ι) :=
    density w p.1 * (f p.1 * (w p.2 * g (Function.update p.1 j p.2)))
  have he (p : (τ → ι) × ι) : F p = G ((exch ι τ j) p) := by
    rcases p with ⟨x,a⟩
    simp only [F,G,exch,Equiv.coe_fn_mk,Function.update_idem,Function.update_eq_self]
    linear_combination -(f (Function.update x j a) * g x) * dens_exch w j x a
  have h := Fintype.sum_equiv (exch ι τ j) F G he
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at h
  simpa only [bracket,avg,F,G,sum_mul,mul_sum] using h

def labels (F : Finset ι → ℝ) (S : Finset τ) (x : τ → ι) :=
  if (S.image x).card = S.card then F (S.image x) else 0

omit [Fintype ι] [Fintype τ] in
lemma image_update (x : τ → ι) (S : Finset τ) {j : τ} (hj : j ∉ S) (a : ι) :
    S.image (Function.update x j a) = S.image x := by
  apply image_congr
  intro i hi
  simp [show i ≠ j from by rintro rfl; contradiction]

omit [Fintype τ] in
lemma avg_skip (w : ι → ℝ) (hw : ∑ i, w i = 1) (F : Finset ι → ℝ) (S : Finset τ)
    {j : τ} (hj : j ∉ S) : avg w j (labels F S) = labels F S := by
  ext x
  simp only [avg,labels,image_update x S hj,← sum_mul,hw,one_mul]

def extend (w : ι → ℝ) (F : Finset ι → ℝ) (J : Finset ι) : ℝ :=
  ∑ i, if i ∈ J then 0 else w i * F (insert i J)

omit [Fintype τ] in
lemma avg_label (w : ι → ℝ) (F : Finset ι → ℝ) (S : Finset τ)
    {j : τ} (hj : j ∉ S) :
    avg w j (labels F (insert j S)) = labels (extend w F) S := by
  ext x
  simp only [avg,labels,image_insert,Function.update_self,image_update x S hj,
    card_insert_of_notMem hj]
  have hle : (S.image x).card ≤ S.card := card_image_le
  by_cases hi : (S.image x).card = S.card
  · rw [ite_eq_left hi]
    apply sum_congr rfl
    intro a _
    by_cases ha : a ∈ S.image x
    · simp [ha,hi]
    simp [ha,hi]
  rw [ite_eq_right hi]
  apply sum_eq_zero
  intro a _
  have ht : (insert a (S.image x)).card ≠ S.card + 1 := by
    by_cases ha : a ∈ S.image x
    · rw [insert_eq_of_mem ha]
      omega
    rw [card_insert_of_notMem ha]
    omega
  simp [ht]

#print axioms vol_extend
#print axioms avg_symm
#print axioms avg_label
end RA18.Volume.Flags
