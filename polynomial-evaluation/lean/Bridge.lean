import MF25.Main
import MatrixCertificates.MultiplicationClassifyResult
import MatrixCertificates.Degree31Result

/-! Optional bridge to Xu's pinned formalization, compiled by code/replay_xu.py. -/
namespace MF25.Replay
open Polynomial MultiplicationBudget
variable {V : MF25.Space ℝ} {m n : ℕ} {p : ℝ[X]}

theorem input_eq : initial ℝ = inputs ℝ := by
  rw [initial,inputs,← Submodule.span_union]
  congr 1

theorem forward (h : Reach m V) (q : Computes V n p) :
    Computes (inputs ℝ) (m+n) p := by
  induction h generalizing n with
  | start => rw [zero_add,← input_eq]; exact q
  | step base hf hg ih =>
    rw [Nat.succ_add,← Nat.add_succ]
    exact ih (.gate hf hg q)

theorem backward (q : Computes V n p) (h : Reach m V) :
    ∃ W, Reach (m+n) W ∧ p ∈ W := by
  induction q generalizing m with
  | finish hp => exact ⟨_,h,hp⟩
  | gate hf hg _ ih =>
    rw [Nat.add_succ,← Nat.succ_add]
    exact ih (h.step hf hg)

theorem can_iff : Can m p ↔ ∃ n ≤ m, Computes (inputs ℝ) n p := by
  constructor
  · rintro ⟨n,le,V,h,hp⟩
    exact ⟨n,le,forward h (.finish hp)⟩
  · rintro ⟨n,le,prog⟩
    have h : Reach 0 (inputs ℝ) := input_eq ▸ Reach.start
    exact ⟨n,le,by simpa using backward prog h⟩

theorem same {r : ℕ} (pos : 0 < r) : outputs 6 r = Upper.coefficientOutputs r := by
  ext x
  constructor
  · rintro ⟨p,h,deg,eq⟩
    obtain ⟨n,le,q⟩ := can_iff.mp h
    exact ⟨p,n,le,q,natDegree_eq_of_degree_eq_some deg,fun i => (eq i).symm⟩
  · rintro ⟨p,n,le,q,deg,eq⟩
    have nz : p ≠ 0 := by intro z; rw [z,natDegree_zero] at deg; omega
    exact ⟨p,can_iff.mpr ⟨n,le,q⟩,by rw [degree_eq_natDegree nz,deg],fun i => (eq i).symm⟩

theorem covered_iff {r : ℕ} (pos : 0 < r) : Covered 6 r ↔ SixDenseAt r := by
  unfold Covered SixDenseAt
  rw [same pos]

theorem six : d 6 = 30 ∨ d 6 = 32 := by
  have le : 30 ≤ d 6 := (maximum 6).2 ((covered_iff (by decide : 0 < 30)).mpr six_dense_at_thirty)
  have den : SixDenseAt (d 6) := (covered_iff (by omega)).mp (maximum 6).1
  have ub := six_dense_degree_le den
  have gap : d 6 ≠ 31 := fun e => not_six_dense_at_thirty_one (e ▸ den)
  omega

theorem remaining : d 6 = 32 ↔
    ∀ v : Fin 33 → ℝ, v (Fin.last 32) ≠ 0 → v ∈ closure Classify32.dominantOutputs := by
  rw [← Classify32.six_dense_iff_three_charts,← covered_iff (by decide : 0 < 32)]
  constructor
  · intro h; exact h ▸ (maximum 6).1
  · intro h; have := (maximum 6).2 (show 32 ∈ {r | Covered 6 r} from h)
    rcases six with a|a <;> omega

#print axioms six
#print axioms remaining
#print axioms MultiplicationBudget.Classify32.cover_with_hypersurface
#print axioms MultiplicationBudget.minimal_cost_degree_thirty
#print axioms MultiplicationBudget.minimal_cost_degree_thirty_one
end MF25.Replay
