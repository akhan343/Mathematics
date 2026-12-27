module
public import RA18.Cutoff
public import RA18.HeightExplicit
public import RA18.GridTest
@[expose] public section
/-! A decision procedure in the rank. The elementary formula only involves
natural-number arithmetic. A positive Boolean result means the rank is safe. -/
namespace RA18.Height
open Penalty
variable {r n : ℕ}

theorem polynomial_explicit (hr : 0 < r) : HasPolynomial r (explicitHeight r) := by
  obtain ⟨m,hm,h⟩ := exists_design hr
  obtain ⟨hne,he⟩ := annihilates _ _ _ h
  exact ⟨designEquation m r,hne,
    (output_weight (objective m r) (penalty m r) _ _).trans (explicit_bound hm),he⟩

def size (r : ℕ) : ℕ := rowsNeeded r (explicitHeight r)

theorem size_spec (hr : 0 < r) : 8 ≤ size r ∧ r < size r := by
  have h := four_le_explicit r
  exact ⟨Nat.mul_le_mul (show 2 ≤ 2 * Higher.count r by
    have := hr.trans_le (rank_le_count r)
    omega) h, enough_rows hr (by omega)⟩

theorem decide_iff (hr : 0 < r) :
    (∃ m, r < m ∧ ¬ statement m r) ↔ witness (size r) r :=
  transfer hr (polynomial_explicit hr) rfl (size_spec hr).1 (size_spec hr).2

def decision (r : ℕ) : Bool := !(Grid.sparseTest (size r) r (Higher.count r))

theorem decision_iff (hr : 0 < r) :
    decision r = true ↔ ∀ n, r < n → statement n r := by
  have h := decide_iff hr
  have he : Grid.sparseTest (size r) r (Higher.count r) = true ↔ witness (size r) r :=
    Grid.sparseTest_iff _ _ _
  rw [decision,Bool.not_eq_true',← Bool.not_eq_true,he,← h]
  simp

theorem decision_all :
    Conjecture ↔ ∀ r : ℕ, 0 < r → decision r = true :=
  ⟨fun h r hr => (decision_iff hr).mpr fun n hn => h n r hr hn,
    fun h n r hr hn => (decision_iff hr).mp (h r hr) n hn⟩

theorem one_size (hr : 0 < r) :
    (∀ n, r < n → statement n r) ↔ statement (size r) r := by
  have hn := (size_spec hr).2
  refine ⟨fun h => h _ hn,fun h m hm => ?_⟩
  by_contra hn'
  obtain ⟨Z,hZ,_⟩ := (decide_iff hr).mp ⟨m,hm,hn'⟩
  exact Grid.sound (hr.trans hn) hZ h

#print axioms polynomial_explicit
#print axioms decision_iff
#print axioms decision_all
#print axioms one_size
end RA18.Height

