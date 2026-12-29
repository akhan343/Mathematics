module
public import FR09.Family
public import FR09.Circulant
import Mathlib.Tactic

/-! An orthogonal-matrix criterion for the equal-weight, transposed subclass. -/
@[expose] public section
noncomputable section
open Matrix
namespace FR09

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "Mat" => Matrix ι ι ℂ
local notation "n" => (Fintype.card ι : ℂ)

/-- Real scaled orthogonality with a prescribed sum on each unordered pair.
We use the complex embedding, stating the reality condition explicitly. -/
structure RealPair (W : Mat) : Prop where
  real : Wᴴ = Wᵀ
  zero : ∀ i, W i i = 0
  pair : ∀ i j, i ≠ j → ‖W i j‖^2 + ‖W j i‖^2 = 2
  left : W * Wᴴ = (n-1) • (1 : Mat)
  right : Wᴴ * W = (n-1) • (1 : Mat)

namespace RealPair

def α : ℂ := (1 + Complex.I) / 2
def β : ℂ := (1 - Complex.I) / 2
def mix (X Y : Mat) := α • X + β • Y

private theorem star_α : star α = β := by simp [α,β,sub_eq_add_neg]
private theorem star_β : star β = α := by simp [α,β]
private theorem sum_sq : α*α+β*β = 0 := by
  unfold α β
  linear_combination (1/2:ℂ)*Complex.I_mul_I
private theorem twice : α*β+β*α = 1 := by
  unfold α β
  linear_combination (-1/2:ℂ)*Complex.I_mul_I

omit [Fintype ι] [DecidableEq ι] in
theorem transpose_mix (X : Mat) : (mix X Xᵀ)ᵀ = mix Xᵀ X := by
  simp [mix]

omit [Fintype ι] [DecidableEq ι] in
private theorem lengths (X : Mat) (i j : ι) :
    ‖mix X Xᵀ i j‖^2 + ‖mix X Xᵀ j i‖^2 = ‖X i j‖^2 + ‖X j i‖^2 := by
  simp only [mix, Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,transpose_apply,
    Complex.sq_norm,Complex.normSq_apply,α,β,div_eq_mul_inv]
  norm_num [Complex.mul_re,Complex.mul_im]
  ring

omit [DecidableEq ι] in
theorem identities (X Y : Mat) (h : X*Y = Y*X) :
    mix X Y * mix Y X = mix Y X * mix X Y ∧
    mix X Y * mix Y X = (1/2:ℂ) • (X*X + Y*Y) ∧
    mix X Y * mix X Y + mix Y X * mix Y X = X*Y + Y*X := by
  simp only [mix,Matrix.mul_add,Matrix.add_mul,Matrix.smul_mul,Matrix.mul_smul,
    smul_add,smul_smul,h]
  have h₁ : α*α = -(β*β) := eq_neg_of_add_eq_zero_left sum_sq
  have h₂ : α*β = 1/2 := by linear_combination (1/2:ℂ)*twice
  rw [mul_comm β α,h₁,h₂]
  constructor
  · module
  constructor <;> module

theorem phases {W : Matrix ι ι ℂ} (h : RealPair W) :
    PhasePair (mix W Wᵀ) (mix W Wᵀ)ᵀ 2 := by
  have ht : (Wᵀ)ᴴ = W := by rw [← h.real,conjTranspose_conjTranspose]
  have hh : (mix W Wᵀ)ᴴ = mix W Wᵀ := by
    simp only [mix,conjTranspose_add,conjTranspose_smul,star_α,star_β,h.real,ht,add_comm]
  have hu (i j : ι) (hij : i ≠ j) : ‖mix W Wᵀ i j‖ = 1 := by
    have hji : mix W Wᵀ j i = star (mix W Wᵀ i j) := by
      rw [← conjTranspose_apply,hh]
    have he := lengths W i j
    rw [hji,norm_star,h.pair i j hij] at he
    nlinarith [norm_nonneg (mix W Wᵀ i j)]
  have hl : W * Wᵀ = (n-1) • (1 : Mat) := by rw [← h.real, h.left]
  have hr : Wᵀ * W = (n-1) • (1 : Mat) := by rw [← h.real, h.right]
  obtain ⟨hc,_,hb⟩ := identities W Wᵀ (hl.trans hr.symm)
  refine ⟨hh,?_,?_,?_,hu,?_,?_,?_⟩
  · rw [transpose_mix]; simp only [mix,conjTranspose_add,conjTranspose_smul,star_α,star_β,
      h.real,ht,add_comm]
  · simp [mix,h.zero]
  · simp [mix,h.zero]
  · exact fun i j hij => hu j i hij.symm
  · rw [transpose_mix]; exact hc
  · rw [transpose_mix]
    norm_num
    rw [hb,hl,hr]
    module

theorem of_phases {W : Matrix ι ι ℂ} (h : PhasePair W Wᵀ 2) : RealPair (mix W Wᵀ) := by
  have hs : (mix W Wᵀ)ᴴ = (mix W Wᵀ)ᵀ := by
    rw [transpose_mix]
    simp only [mix,conjTranspose_add,conjTranspose_smul,star_α,star_β,
      h.hermA,h.hermB,add_comm]
  obtain ⟨hc,hb,_⟩ := identities W Wᵀ h.comm
  have hl : mix W Wᵀ * (mix W Wᵀ)ᴴ = (n-1) • (1 : Mat) := by
    have he := h.balance
    norm_num at he
    rw [hs,transpose_mix,hb,he,smul_smul]
    module
  refine ⟨hs,by simp [mix,h.diagA],?_,hl,?_⟩
  · intro i j hij
    rw [lengths,h.flatA i j hij,h.flatA j i hij.symm]
    norm_num
  · rw [← hl,hs,transpose_mix,hc]

theorem iff_transpose :
    (∃ W : Mat, RealPair W) ↔ ∃ A : Mat, PhasePair A Aᵀ 2 :=
  ⟨fun ⟨_,h⟩ => ⟨_,h.phases⟩,fun ⟨_,h⟩ => ⟨_,of_phases h⟩⟩

end RealPair

theorem PhasePair.equal_block {A B : Matrix ι ι ℂ} (h : PhasePair A B 2) :
    Conference (block A (B + Complex.I • (1 : Mat))) := by
  have he : (B + Complex.I • (1 : Mat))ᴴ =
      B + (-Complex.I) • (1 : Mat) := by simp [h.hermB]
  apply (block_iff h.hermA h.diagA h.flatA _ _ _ _).mpr
  · rw [he]
    have hb := h.balance
    norm_num at hb
    simp only [Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,
      Matrix.mul_one,smul_add,smul_smul,neg_mul,Complex.I_mul_I]
    rw [show A*A = (2*(n-1)) • (1 : Mat) - B*B from eq_sub_of_add_eq hb]
    module
  · intro i j
    by_cases hij : i = j
    · subst j; simp [h.diagB]
    · simp [hij,h.flatB i j hij]
  · simp [Matrix.mul_add,Matrix.add_mul,h.comm]
  · rw [he]
    simp [Matrix.mul_add,Matrix.add_mul,h.comm]
  · rw [he]
    simp only [Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,
      Matrix.mul_one]
    module

theorem RealPair.frame {W : Matrix ι ι ℂ} (h : RealPair W) (hn : 0 < Fintype.card ι) :
    ExistsETF (Fintype.card ι) :=
  h.phases.equal_block.existsETF hn (by simp [two_mul])

theorem RealPair.of_signal [AddCommGroup ι] (r : ι → ℝ)
    (hz : r 0 = 0) (hp : ∀ j, j ≠ 0 → r j ^ 2 + r (-j) ^ 2 = 2)
    (hc : ∀ s, ∑ j, r j * r (j+s) = if s = 0 then (Fintype.card ι : ℝ)-1 else 0) :
    RealPair (circulant (fun j => (r j : ℂ))) := by
  have hh : ∀ s, ∑ j, (r j : ℂ) * (r (j+s) : ℂ) = if s = 0 then n-1 else 0 := by
    intro s
    simpa [Complex.ofReal_sum, apply_ite] using congrArg Complex.ofReal (hc s)
  have hl : circulant (fun j => (r j : ℂ)) * (circulant (fun j => (r j : ℂ)))ᴴ =
      (n-1) • (1 : Mat) := by
    ext i j
    simp only [Matrix.mul_apply,conjTranspose_apply,circulant_apply,Complex.star_def,
      Complex.conj_ofReal,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
    calc
      _ = ∑ k, (r k : ℂ) * (r (k + (j-i)) : ℂ) := by
        refine Fintype.sum_equiv (Equiv.subLeft i) _ _ fun x => ?_
        simp only [Equiv.subLeft_apply,show i - x + (j - i) = j - x by abel]
      _ = _ := by rw [hh]; simp [sub_eq_zero,eq_comm]
  refine ⟨?_,?_,?_,hl,?_⟩
  · ext i j; simp
  · simp [hz]
  · intro i j hij
    have h := hp (i-j) (sub_ne_zero.mpr hij)
    simpa [Complex.norm_real, Real.norm_eq_abs,sq_abs] using h
  · rw [← hl,conjTranspose_circulant,circulant_mul_comm]

theorem RealPair.sufficient (h : ∀ d : ℕ, 3 ≤ d → Odd d →
    ∃ W : Matrix (Fin d) (Fin d) ℂ, RealPair W) :
    Conjecture := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro hd
    by_cases he : d = 2
    · rw [he]
      exact paley_etf le_rfl (show Nat.Prime 3 from by decide).isPrimePow
    by_cases hv : d % 2 = 0
    · have hh := (ih (d/2) (by omega) (by omega)).double (by omega)
      rwa [show 2*(d/2)=d by omega] at hh
    obtain ⟨W,hw⟩ := h d (by omega) (Nat.odd_iff.mpr (by omega))
    simpa using hw.frame (by simp; omega)

end FR09
