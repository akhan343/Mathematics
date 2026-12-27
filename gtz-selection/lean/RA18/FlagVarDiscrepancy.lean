module
public import RA18.FlagVarDistance
@[expose] public section

/-! A finite discrepancy estimate valid for every fixed-size
determinantal law on twenty positions and every real vector family. -/
noncomputable section
open Matrix Finset
namespace RA18.Volume.FlagVar

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
variable {r : ℕ}

theorem one_total (B : Finset (Finset ι)) (m : Finset ι → ℝ) (k : ℕ)
    (hk : ∀ S ∈ B, S.card = k) : ∑ i, oneMass B m i = k * ∑ S ∈ B, m S := by
  simp only [oneMass,sum_filter]
  rw [sum_comm,mul_sum]
  exact sum_congr rfl fun S hS => by simp [hk _ hS]

omit [Fintype ι] in
theorem row_psd (A : Frame ι r) (S : Finset ι) : 0 ≤ (rowGram A S).det := by
  have h : (A * Aᵀ).PosSemidef := by
    simpa using posSemidef_self_mul_conjTranspose A
  exact (h.submatrix (Subtype.val : S → ι)).det_nonneg

/-- A measure of distance from size-twenty inclusion masses. The two
Gram families in this statement may even be chosen independently. -/
theorem discrepancy (A : Frame ι r)
    (hfull : ∃ S ∈ powersetCard r univ, 0 < (rowGram A S).det) (hk : 20 ≤ r)
    (p : ι → ℝ) (u : ι → κ → ℝ) (hn : ∀ i, 0 ≤ p i)
    (hp : ∑ i, p i = 1) (hu : ∀ i, u i ⬝ᵥ u i = 1) :
    let B := powersetCard 20 (univ : Finset ι)
    let m := fun S => (rowGram A S).det
    let z := ∑ S ∈ B, m S
    let a := oneMass B m
    let b := fun i j => if i = j then 0 else twoMass B m i j
    z * gap (cov p u) ≤ 4*(∑ i, |a i-20*z*p i|) +
       (∑ i, ∑ j, |b i j - 380*z*(p i*p j*(1-test u i j))|) / 10 := by
  intro B m z a b
  have hz : 0 ≤ z := sum_nonneg fun _ _ => row_psd A _
  have ha (i) : 0 ≤ a i := sum_nonneg fun _ _ => row_psd A _
  have hh : ∑ i, a i = 20*z := by
    simpa using one_total B m 20 (fun S h => (mem_powersetCard.mp h).2)
  refine distance p u hn hp hu _ _ _ hz ha hh ?_
  intro i j
  by_cases hij : i = j
  · simp only [b,ite_eq_left hij,mul_zero]
    exact mul_nonneg (ha _) (ha _)
  simp only [b,ite_eq_right hij]
  exact gram_pair A hfull hk i j hij

theorem gap_at_target (B : Matrix κ κ ℝ)
    (h₂ : (B^2).trace = 1/2) (h₄ : (B^4).trace = 11/48) :
    gap B = 1/18 := by
  norm_num [gap,h₂,h₄]

#print axioms discrepancy
#print axioms gap_at_target
end RA18.Volume.FlagVar
