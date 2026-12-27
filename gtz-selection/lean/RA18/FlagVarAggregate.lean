module
public import RA18.FlagVarAverage
@[expose] public section

/-! A lower bound for the energy of the first residual. -/
noncomputable section
open Matrix Finset
namespace RA18.Volume.FlagVar
open RA18.Volume.Flags (vol)
variable {ι : Type} [Fintype ι] [DecidableEq ι] {r : ℕ} {x c : ℝ}

def profile : Fin 7 → ℕ × ℕ :=
  ![(0,1),(0,2),(0,3),(0,4),(0,20),(1,19),(2,18)]

theorem profile_le (i : Fin 7) : (profile i).1 + (profile i).2 ≤ 20 := by
  fin_cases i <;> decide

def term (A : Frame ι r) (x : ℝ) (i : Fin 7) :=
  deviation A x (profile i).1 (profile i).2

theorem profile_sum (A : Frame ι r) (B : Finset ι) (x : ℝ) :
    ∑ i, term A x i B = totalError (dualRows A B x) * vol A B := by
  simp [Fin.sum_univ_succ,term,profile,totalError,deviation,add_mul,add_assoc]

theorem basis_le (A : Frame ι r) (B : Finset ι) (hb : B.card = r)
    (hr : 20 ≤ r) (hx : 0 < x) :
    vol A B ^ 2 ≤ 2800000000 * ∑ i, (term A x i B)^2 := by
  have h : 1/20000 * vol A B ≤ ∑ i, term A x i B := by
    rw [profile_sum]
    rcases (row_psd A B).eq_or_lt with h|h
    · rw [show vol A B = 0 from h.symm,mul_zero,mul_zero]
    exact mul_le_mul_of_nonneg_right
      (separation _ (dual_full A B h hb x hx) hr).le h.le
  have h0 : 0 ≤ vol A B := row_psd _ _
  have he := (pow_le_pow_left₀ (by positivity) h 2).trans (cs univ (fun i => term A x i B))
  rw [card_univ,Fintype.card_fin] at he
  norm_num at he
  linarith only [he]

theorem Control.aggregate (h : Control (Fintype.card ι) r x c)
    (A : Frame ι r) (ha : isotropic A (fun _ => 1)) (hx : 0 < x) :
    M A 0 ≤ 19600000000 * (4*c)^40 * eta A x := by
  rw [M_eq,Nat.sub_zero]
  calc
    _ ≤ ∑ B ∈ powersetCard r univ, 2800000000 * ∑ i, (term A x i B)^2 :=
      sum_le_sum fun B hB => basis_le A B (mem_powersetCard.mp hB).2 h.hr hx
    _ = 2800000000 * ∑ i, energy r (term A x i) := by
      rw [← Finset.mul_sum,sum_comm]
      rfl
    _ ≤ 2800000000 * ∑ _i : Fin 7, (4*c)^40 * eta A x := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => ?_) (by positivity)
      exact h.average A ha hx _ _ (profile_le i)
    _ = _ := by
      rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
      push_cast
      ring

#print axioms Control.aggregate
end RA18.Volume.FlagVar
