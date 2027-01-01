module

public import MF31.GenBlock
public import MF31.GenReduction
public import MF31.RootCount

/-!
# Reduction through order six

The angular estimate excludes four or more roots of det(zI+A) in the
closed right half-plane through order six. Thus a hypothetical unstable
matrix in these orders gives the same cube problem as a single bad pair.
-/

@[expose] public section
namespace MF31
open Matrix Polynomial Angular
noncomputable section

namespace Cube

/-- A dimension-free reduction under a count hypothesis with multiplicities. -/
theorem witness_of_count {m : ℕ} (A : Matrix (Fin (m+2)) (Fin (m+2)) ℝ)
    (h : IsP2 A) (hs : ¬ Stable A)
    (count : ∀ u : Fin 2 ⊕ Fin m → ℂ, (∀ z : ℂ, aeval z (-A).charpoly = ∏ i, (z - u i)) →
      (Finset.univ.filter (fun i => 0 ≤ (u i).re)).card < 4) :
    ∃ F : Point m → Point m, Witness F := by
  obtain ⟨x,y,S,T,U,B,hx,hy,hst,hts,hblk,hb⟩ := block_form A h hs matrix_split count
  exact witness_of_block A h x y hx hy S T U B hst hts hblk hb

theorem count_lt_four {m : ℕ} (hm : m ≤ 4) (A : Matrix (Fin (m+2)) (Fin (m+2)) ℝ)
    (h : IsP2 A) (u : Fin 2 ⊕ Fin m → ℂ)
    (hu : ∀ z : ℂ, aeval z (-A).charpoly = ∏ i, (z - u i)) :
    (Finset.univ.filter (fun i => 0 ≤ (u i).re)).card < 4 := by
  have hc := matrix_count A (by omega) h u hu
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at hc
  omega

theorem witness_of_unstable {m : ℕ} (hm : m ≤ 4) (A : Matrix (Fin (m+2)) (Fin (m+2)) ℝ)
    (h : IsP2 A) (hs : ¬ Stable A) : ∃ F : Point m → Point m, Witness F :=
  witness_of_count A h hs (count_lt_four hm A h)

end Cube

namespace Six

theorem block_form (A : Matrix (Fin 6) (Fin 6) ℝ) (h : IsP2 A) (hs : ¬ Stable A) :
    ∃ (x y : ℝ) (S : Matrix (Fin 6) (Fin 2 ⊕ Fin 4) ℝ)
      (T : Matrix (Fin 2 ⊕ Fin 4) (Fin 6) ℝ)
      (U : Matrix (Fin 2) (Fin 4) ℝ) (B : Matrix (Fin 4) (Fin 4) ℝ),
      0 < x ∧ y ≠ 0 ∧ S*T = 1 ∧ T*S = 1 ∧
      T*A*S = fromBlocks !![-x,-y;y,-x] U 0 B ∧ Stable B :=
  Cube.block_form (m := 4) A h hs matrix_split (Cube.count_lt_four (m := 4) le_rfl A h)

end Six
end
end MF31
