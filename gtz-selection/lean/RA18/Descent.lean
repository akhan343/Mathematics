module
public import RA18.CauchyDefs
@[expose] public section
/-! Coefficient descent for the volume-sampled polynomial.
At every index contract the sampled frame along one row. -/

open Matrix Finset
noncomputable section
namespace RA18.Volume
variable {ι : Type} [DecidableEq ι] {r : ℕ}

def sqmass (A : Frame ι r) (d : ι → ℝ) (S : Finset ι) :=
  (∏ i ∈ S, d i) * (rowGram A S).det ^ 2

lemma zero_sqmass (A : Frame ι r) (d : ι → ℝ) {i : ι} (hi : A i = 0)
    {S : Finset ι} (hS : i ∈ S) : sqmass A d S = 0 := by
  have hh : (rowGram A S).det = 0 := by
    apply Matrix.det_eq_zero_of_row_eq_zero (⟨i,hS⟩ : S)
    intro j
    simp [rowGram,Matrix.mul_apply,show ∀ k, A i k = 0 from fun k => congrFun hi k]
  simp [sqmass,hh]

variable [Fintype ι]
def coeff (A : Frame ι r) (d : ι → ℝ) (j : ℕ) :=
  ∑ S ∈ powersetCard j (univ : Finset ι), sqmass A d S

def poly (A : Frame ι r) (d : ι → ℝ) (x : ℝ) :=
  ∑ j ∈ range (r+1), (-x)^(r-j) * coeff A d j

def lower (A : Frame ι r) (d : ι → ℝ) (x : ℝ) :=
  ∑ j ∈ range (r+1), (j:ℝ)*(-x)^(r-j) * coeff A d j

def isotropic (A : Frame ι r) (d : ι → ℝ) : Prop :=
  ∑ i, d i • vecMulVec (A i) (A i) = 1

def slice (A : Frame ι r) (d : ι → ℝ) (i : ι) (j : ℕ) :=
  ∑ S ∈ powersetCard (j+1) (univ : Finset ι) with i ∈ S, sqmass A d S

def part (A : Frame ι (r+1)) (d : ι → ℝ) (x : ℝ) (i : ι) :=
  ∑ j ∈ range (r+1), (-x)^(r-j) * slice A d i j

lemma sum_slice (A : Frame ι r) (d : ι → ℝ) (j : ℕ) :
    ∑ i, slice A d i j = ((j:ℝ)+1) * coeff A d (j+1) := by
  simp only [slice,Finset.sum_filter,coeff]
  rw [sum_comm,Finset.mul_sum]
  apply sum_congr rfl
  intro S hs
  rw [← Finset.sum_filter]
  simp [(mem_powersetCard.mp hs).2]

lemma split_sum (A : Frame ι (r+1)) (d : ι → ℝ) (x : ℝ) :
    lower A d x = ∑ i, part A d x i := by
  rw [lower,Finset.sum_range_succ',Nat.cast_zero,zero_mul,zero_mul,add_zero]
  unfold part
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [← Finset.mul_sum,sum_slice,Nat.cast_succ,Nat.add_sub_add_right]
  ring

lemma part_zero (A : Frame ι (r+1)) (d : ι → ℝ) (x : ℝ) (i : ι) (hi : A i = 0) :
    part A d x i = 0 := by
  apply sum_eq_zero
  intro j _
  apply mul_eq_zero_of_right
  apply Finset.sum_eq_zero
  intro S hS
  exact zero_sqmass A d hi (mem_filter.mp hS).2

def Contracts (A : Frame ι (r+1)) (B : Frame ι r) (i : ι) :=
  B i = 0 ∧ ∀ J : Finset ι, i ∉ J →
    (rowGram A (insert i J)).det = (A i ⬝ᵥ A i) * (rowGram B J).det

lemma slice_eq (A : Frame ι (r+1)) (B : Frame ι r) (i : ι) (h : Contracts A B i)
    (d : ι → ℝ) (j : ℕ) :
    slice A d i j = (d i * (A i ⬝ᵥ A i)^2) * coeff B d j := by
  have hsum : coeff B d j =
      ∑ S ∈ powersetCard j (univ : Finset ι) with i ∉ S, sqmass B d S := by
    rw [coeff,sum_filter]
    apply sum_congr rfl
    intro S _
    by_cases hi : i ∈ S
    · simp [hi,zero_sqmass B d h.1 hi]
    simp [hi]
  rw [hsum,mul_sum]
  symm
  apply Finset.sum_bij (fun J _ => insert i J)
  · intro J hJ
    obtain ⟨hm,hne⟩ := mem_filter.mp hJ
    simp [hne,(mem_powersetCard.mp hm).2]
  · intro J hJ K hK he
    simpa [(mem_filter.mp hJ).2,(mem_filter.mp hK).2] using congrArg (fun S => S.erase i) he
  · intro S hS
    obtain ⟨hm,hi⟩ := mem_filter.mp hS
    exact ⟨S.erase i,by simp [card_erase_of_mem hi,(mem_powersetCard.mp hm).2],insert_erase hi⟩
  · intro J hJ
    have hne := (mem_filter.mp hJ).2
    rw [sqmass,sqmass,prod_insert hne,h.2 J hne]
    ring

lemma part_eq (A : Frame ι (r+1)) (B : Frame ι r) (i : ι) (h : Contracts A B i)
    (d : ι → ℝ) (x : ℝ) :
    part A d x i = (d i * (A i ⬝ᵥ A i)^2) * poly B d x := by
  unfold part poly
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  rw [slice_eq A B i h d]
  ring

def Contraction (ι : Type) [Fintype ι] [DecidableEq ι] (r : ℕ) : Prop :=
  ∀ (A : Frame ι (r+1)) (d : ι → ℝ), isotropic A d → ∀ i, A i ≠ 0 →
    ∃ B : Frame ι r, isotropic B d ∧ Contracts A B i

lemma lower_pos (A : Frame ι (r+1)) (d : ι → ℝ) (hd : ∀ i, 0 < d i) (ha : isotropic A d)
    (x : ℝ) (hrec : ∀ i, A i ≠ 0 → ∀ B : Frame ι r, isotropic B d → Contracts A B i → 0 < poly B d x)
    (hcon : Contraction ι r) : 0 < lower A d x := by
  have hpos (i : ι) (hi : A i ≠ 0) : 0 < part A d x i := by
    obtain ⟨B,hb,h⟩ := hcon _ _ ha _ hi
    rw [part_eq A B i h]
    exact mul_pos (mul_pos (hd i) (pow_pos (self_pos hi) 2)) (hrec i hi B hb h)
  have hn : ∃ i, A i ≠ 0 := by
    by_contra! he
    have H := congrArg (fun X : Matrix (Fin (r+1)) (Fin (r+1)) ℝ => X 0 0) ha
    simp [Matrix.sum_apply,vecMulVec,he] at H
  obtain ⟨i,hi⟩ := hn
  rw [split_sum]
  refine sum_pos' (fun j _ => ?_) ⟨i,mem_univ _,hpos i hi⟩
  by_cases h : A j = 0
  · exact (part_zero A d x j h).ge
  exact (hpos j h).le

#print axioms lower_pos
end RA18.Volume
