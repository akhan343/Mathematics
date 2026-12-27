module
public import Transfer.Compact

/-! A finite sum and product formula, including any gaps in the
covered degrees. Inputs to the sum are executable integer sign tests. -/
@[expose] public section
namespace MF25.QE
open Finset

def missed (m r : ℕ) : ℕ := (!Compact.check m r).toNat

theorem missed_eq (m r : ℕ) : missed m r = 0 ↔ Covered m r := by
  rw [← Compact.check_iff,missed]
  cases Compact.check m r <;> decide

theorem outside (m r : ℕ) (h : d m < r) : missed m r = 1 := by
  have no : Compact.check m r ≠ true :=
    fun a => h.not_ge ((maximum m).2 ((Compact.check_iff m r).mp a))
  simp [missed,Bool.eq_false_iff.mpr no]

theorem cutoff (m : ℕ) : d m ≤ m^2+1 := by
  rw [← formula_eq_d,formula]
  exact Nat.findGreatest_le _

def sumFormula (m : ℕ) : ℕ :=
  ∑ t ∈ range (m^2+1), (1 - ∏ r ∈ Icc (t+1) (m^2+1), missed m r)

theorem sumFormula_eq_d (m : ℕ) : sumFormula m = d m := by
  let f (t : ℕ) := 1 - ∏ r ∈ Icc (t+1) (m^2+1), missed m r
  have le := cutoff m
  have z (t : ℕ) (ht : t < d m) : f t = 1 := by
    have h : d m ∈ Icc (t+1) (m^2+1) := mem_Icc.mpr ⟨ht,le⟩
    have hz := (missed_eq m (d m)).mpr (maximum m).1
    simp only [f,prod_eq_zero h hz,Nat.sub_zero]
  have eq : ∑ t ∈ range (d m), f t = ∑ t ∈ range (m^2+1), f t := by
    apply sum_subset (range_mono le)
    intro i _ hi
    have e : d m ≤ i := by simpa using hi
    have h : ∏ r ∈ Icc (i+1) (m^2+1), missed m r = 1 :=
      prod_eq_one fun r hr => outside _ _ (lt_of_le_of_lt e (mem_Icc.mp hr).1)
    simp [f,h]
  change (∑ t ∈ range (m^2+1), f t) = d m
  rw [← eq,sum_congr rfl (fun t ht => z t (mem_range.mp ht))]
  simp

#print axioms MF25.QE.sumFormula_eq_d
end MF25.QE
