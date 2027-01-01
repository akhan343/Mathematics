module

public import MF31.Parity
public import MF31.SixBlock
public import MF31.Small
public import MF31.Deletion

@[expose] public section
namespace MF31
open Matrix Polynomial

/-- The case of fewer than four bad eigenvalues, counted with multiplicity. -/
theorem stable_of_few {m : ℕ} (A : Matrix (Fin (m+2)) (Fin (m+2)) ℝ) (h : IsP2 A)
    (count : ∀ u : Fin 2 ⊕ Fin m → ℂ, (∀ z : ℂ, aeval z (-A).charpoly = ∏ i, (z - u i)) →
      (Finset.univ.filter (fun i => 0 ≤ (u i).re)).card < 4) : Stable A := by
  by_contra hs
  obtain ⟨_,hw⟩ := Cube.witness_of_count A h hs count
  exact Cube.no_witness hw

/-- The original assertion for every order through six, including zero. -/
theorem stability_through_six (n : ℕ) (hn : n ≤ 6) (A : Matrix (Fin n) (Fin n) ℝ)
    (h : IsP2 A) : Stable A := by
  match n with
  | 0 => exact small 0 (by decide) A h
  | 1 => exact small 1 (by decide) A h
  | m+2 => exact stable_of_few A h (Cube.count_lt_four (m:=m) (by omega) A h)

theorem stability_five (A : Matrix (Fin 5) (Fin 5) ℝ) (h : IsP2 A) : Stable A :=
  stability_through_six 5 (by decide) A h

theorem stability_six (A : Matrix (Fin 6) (Fin 6) ℝ) (h : IsP2 A) : Stable A :=
  stability_through_six 6 le_rfl A h

/-- In order seven a single deletion with P square suffices. -/
theorem stability_seven_of_delete (A : Matrix (Fin 7) (Fin 7) ℝ) (h : IsP2 A)
    (i : Fin 7) (hd : IsP ((A.submatrix i.succAbove i.succAbove) *
      (A.submatrix i.succAbove i.succAbove))) : Stable A := by
  refine (stable_iff_delete A h i).mpr (stability_six _ ⟨?_,hd⟩)
  let g : Fin 6 ↪ Fin 7 := ⟨i.succAbove, Fin.succAbove_right_injective⟩
  intro s hs
  change 0 < (A.submatrix g g).principalMinor s
  rw [principalMinor_submatrix]
  exact h.1 _ hs.map

end MF31

#print axioms MF31.stable_of_few
#print axioms MF31.stability_five
#print axioms MF31.stability_six
#print axioms MF31.stability_through_six
#print axioms MF31.stability_seven_of_delete
