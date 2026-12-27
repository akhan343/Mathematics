module
public import RA18.Quartet
@[expose] public section
/-! Real split coordinates for unit insertions in the equality case. -/
open Matrix Finset
open scoped Classical
noncomputable section
namespace RA18.Cuts
open Contact Complete
variable {r : ℕ}
local notation "V" => (Fin r → ℝ)
variable {ι : Type} [Fintype ι] {B : Frame ι r} {y : Fin r → ℝ}

structure Simple (B : Frame ι r) : Prop where
  size : Fintype.card ι = r+1
  balance : Bᵀ *ᵥ (fun _ => 1) = 0
  obt : ∀ i j, i ≠ j → B i ⬝ᵥ B j < 0
  rank : full B

def off (B : Frame ι r) (y : V) (i j : ι) :=
  B i ⬝ᵥ B j - (B i ⬝ᵥ y)*(B j ⬝ᵥ y)

def Inserts (B : Frame ι r) (y : V) : Prop :=
  y ⬝ᵥ y = 1 ∧ ∀ i j, i ≠ j → off B y i j ≤ 0

def coord (B : Frame ι r) (y : V) : ι → ℝ := B *ᵥ ((Bᵀ * B)⁻¹ *ᵥ y)

lemma Simple.restore (H : Simple B) (y : V) : Bᵀ *ᵥ coord B y = y := by
  have hr := full_iff.mp H.rank
  rw [coord,mulVec_mulVec,mulVec_mulVec,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hr),one_mulVec]

lemma Simple.weighted (_H : Simple B) (y : V) (f : ι → ℝ) (i : ι) :
    ∑ j, f j * off B y i j =
    (Bᵀ *ᵥ f) ⬝ᵥ B i - (B i ⬝ᵥ y)*((Bᵀ *ᵥ f) ⬝ᵥ y) := by
  rw [cancel,cancel,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  unfold off
  rw [dotProduct_comm (B j) (B i)]
  ring

lemma Simple.off_sum (H : Simple B) (y : V) (i : ι) : ∑ j, off B y i j = 0 := by
  simpa [H.balance] using H.weighted y (fun _ => 1) i

lemma Simple.cross (H : Simple B) (h : Inserts B y)
    (i j : ι) (hne : coord B y i ≠ coord B y j) :
    B i ⬝ᵥ B j = (B i ⬝ᵥ y)*(B j ⬝ᵥ y) := by
  let f := coord B y
  have eq (k : ι) : ∑ l, f l * off B y k l = 0 := by
    rw [H.weighted,show Bᵀ *ᵥ f = y from H.restore _,h.1,dotProduct_comm y (B k)]
    ring
  have co (l : ι) : ∑ k, off B y k l = 0 := by
    refine Eq.trans (sum_congr rfl fun k _ => ?_) (H.off_sum y l)
    unfold off
    rw [dotProduct_comm (B k) (B l),mul_comm]
  have he : ∑ k, ∑ l, (f k - f l)^2 * off B y k l = 0 := by
    have expand (k l : ι) : (f k - f l)^2 * off B y k l =
        (f k)^2*off B y k l - 2*f k*(f l*off B y k l) + (f l)^2*off B y k l := by ring
    simp only [expand,sum_add_distrib,sum_sub_distrib,← mul_sum,H.off_sum,eq,
      mul_zero,sub_zero,zero_add]
    rw [sum_comm]
    simp [← mul_sum,co]
  have ne (k l : ι) : (f k - f l)^2 * off B y k l ≤ 0 := by
    by_cases hh : k = l
    · simp [hh]
    exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (h.2 k l hh)
  have hh := (sum_eq_zero_iff_of_nonpos (fun k _ => sum_nonpos (fun l _ => ne k l))).mp
    he i (mem_univ _)
  have he' := (sum_eq_zero_iff_of_nonpos (fun l _ => ne i l)).mp hh j (mem_univ _)
  exact sub_eq_zero.mp ((mul_eq_zero.mp he').resolve_left (pow_ne_zero _ (sub_ne_zero.mpr hne)))

lemma Simple.opposite (H : Simple B) (h : Inserts B y)
    (i j : ι) (hne : coord B y i ≠ coord B y j) :
    (B i ⬝ᵥ y)*(B j ⬝ᵥ y) < 0 := by
  rw [← H.cross h i j hne]
  exact H.obt i j (ne_of_apply_ne (coord B y) hne)

lemma Simple.two (H : Simple B) (h : Inserts B y) (i j k : ι)
    (hne : coord B y i ≠ coord B y j) :
    coord B y k = coord B y i ∨ coord B y k = coord B y j := by
  by_contra! hn
  have hp := mul_pos_of_neg_of_neg (H.opposite h k i hn.1) (H.opposite h k j hn.2)
  linarith only [hp,mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (B k ⬝ᵥ y))
    (H.opposite h i j hne).le]

lemma Simple.nonconstant (H : Simple B) (h : Inserts B y) (i : ι) :
    ∃ j, coord B y i ≠ coord B y j := by
  by_contra! hh
  have hf : coord B y = coord B y i • (fun _ => 1 : ι → ℝ) :=
    funext fun j => by simp [← hh j]
  have hz := H.restore y
  rw [hf,mulVec_smul,H.balance,smul_zero] at hz
  have hu := h.1
  simp [← hz] at hu

end RA18.Cuts
