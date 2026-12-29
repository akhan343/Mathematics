import RA17.Pencils

/-! The main statement, with all quantifiers over unrestricted real matrices.
The closed expression 'Graph.answer' is independent of all real-valued data. -/
namespace RA17
open Graph

theorem counts_agree (d r : ℕ) : answer d r = count d r :=
  (answer_eq_mu d r).trans (count_eq_mu d r).symm

theorem classification (d r : ℕ) :
    (∃ A : Fin (answer d r) → Matrix (Fin d) (Fin d) ℤ,
      Uniform r (fun i => (A i).map (Int.cast : ℤ → ℝ))) ∧
    (∀ m < answer d r, ∀ A : Fin m → Mat d,
      ∃ X Y : Mat d, X.rank ≤ r ∧ Y.rank ≤ r ∧ measure A X = measure A Y ∧ X ≠ Y) := by
  rw [counts_agree]
  obtain ⟨x,hx⟩ := optimal_nonempty d r
  exact ⟨⟨integerProbes x,optimal_sound hx⟩,fun _ h A => no_smaller h A⟩

theorem iff_enough (d r m : ℕ) :
    (∃ A : Fin m → Mat d, Uniform r A) ↔ answer d r ≤ m := by
  rw [answer_eq_mu]; exact achievable_iff

theorem strict_gain (d r : ℕ) (h : 2*r ≤ d) :
    mu d r < 4*d*r - 4*r^2 ↔
      ¬ (2^width d r)^(4*d*r - 4*r^2) ∣ (integer d r).natAbs := by
  have he : d^2 - (d-2*r)^2 = 4*d*r - 4*r^2 := by
    have hw : d^2 + 4*r^2 = (d-2*r)^2 + 4*d*r := by
      obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le h
      rw [Nat.add_sub_cancel_left]
      ring
    omega
  rw [← he]
  exact strict_iff d r

/-- Fast branches for the two elementary families. -/
def evaluate (d r : ℕ) : ℕ :=
  if d ≤ 2*r then d^2 else if d = 2*r+1 then d^2-1 else count d r

theorem evaluate_spec (d r : ℕ) : evaluate d r = mu d r := by
  unfold evaluate
  split
  · exact (mu_full (by assumption)).symm
  · split
    · subst d; exact (mu_corank_one r).symm
    · exact count_eq_mu ..

#print axioms classification
#print axioms iff_enough
#print axioms strict_gain
#print axioms evaluate_spec
end RA17
