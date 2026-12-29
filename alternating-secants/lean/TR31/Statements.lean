module

public import TR31.Exceptions
public import TR31.TopQuartic
public import TR31.MixedOrdinary
public import TR31.CurveGraph

/-! Geometric consequences of the fixed-degree tests, exposing every
outstanding certificate and arithmetic assumption in the theorem types. -/
@[expose] public section
namespace TR31

theorem Cubic.by_residue
    (h : ∀ k, 4 ≤ k → k ≤ 12 → ∀ j, CubeAnchor.Curve.j0 k ≤ j → ∀ s,
      secantDim 3 (9*j+5+k) s = expectedDim 3 (9*j+5+k) s)
    (n s : ℕ) (hn : 6 ≤ n) : secantDim 3 n s = predictedDim 3 n s := by
  by_cases ht : n ≤ 9
  · exact small_cubic n s hn ht
  have hd : predictedDim 3 n s = expectedDim 3 n s := by
    unfold predictedDim
    split <;> first | rfl | omega
  rw [hd]
  let k := (n-9)%9+4
  let j := (n-9)/9
  have h₀ : CubeAnchor.Curve.j0 k ≤ j := by
    unfold CubeAnchor.Curve.j0
    dsimp [k,j]
    split <;> omega
  have he : 9*j+5+k=n := by dsimp [j,k]; omega
  have hh := h k (by unfold k; omega) (by unfold k; omega) j h₀ s
  rwa [he] at hh

namespace Quartic

/-- The 4096-order final test is already a theorem. -/
structure LowerLevels : Prop where
  ordinary : ∀ n, 9 ≤ n → n < 17 → ∀ hi, A n hi
  one : ∀ m, 4 ≤ m → m < 12 → ∀ hi, B m hi
  two : ∀ m, m < 8 → ∀ hi, C m hi
  three : ∀ m, m < 8 → D m

theorem short_range (h : LowerLevels) (n s : ℕ) (hn : 9 ≤ n)
    (hs : s ≤ total n false ∨ total n true ≤ s) :
    secantDim 4 n s = expectedDim 4 n s :=
  range ⟨h.ordinary,h.one,h.two,h.three,four⟩ n s hn hs

theorem small_range (n s : ℕ) (hn : 9 ≤ n) (hu : n ≤ 15)
    (h : ∀ hi, A n hi) : secantDim 4 n s = expectedDim 4 n s := by
  have hl : total n false * (4*(n-4)+1) ≤ secRank 4 n (total n false) := by
    have hdim : 4*n-15=4*(n-4)+1 := by omega
    simpa [target,hdim,Cubic.count,secRank] using! Split.W.lower (h false)
  have hh : n.choose 4 ≤ secRank 4 n (total n true) := by
    simpa [target,Cubic.count,secRank] using! Split.W.lower (h true)
  have hgap := gap n hn
  have hg : total n true ≤ total n false + 1 := by omega
  rw [secantDim_eq_secRank]
  exact_mod_cast of_endpoints 4 n _ (secRank_one _ _ (by decide) (by omega)).le
    hl (hh.trans (secRank_mono 4 n hg)) s

end Quartic
namespace Mixed

/-- An explicit sufficient condition for the fourth-power prediction.
The three count checks are arithmetical conditions on auxiliary schedules.
The other premises list the requisite minors. -/
theorem quartic_full {P : Pool}
    (aux : ℕ → Node) (two three : ℕ → Fin 4 → Node)
    (first : ∀ n, 16 ≤ n → ∀ i, Join 1 (aux n) (two (n+8) i.castSucc)
      (standardOne aux (n+8) i))
    (second : ∀ n, 24 ≤ n → ∀ i, Join 2 (two n 3) (three (n+8) i) (two (n+8) i))
    (third : ∀ n, 32 ≤ n → ∀ i, Derive P n (three n i))
    (small : ∀ n, 9 ≤ n → n ≤ 15 → ∀ hi, Quartic.A n hi)
    (tb : TraceBases) (base : (standardSchedule aux two three).Bases)
    (hp : P.Checked) (n s : ℕ) (hn : 8 ≤ n) :
    secantDim 4 n s = predictedDim 4 n s := by
  by_cases h : n = 8
  · subst n; exact small_quartic s
  have hd : predictedDim 4 n s = expectedDim 4 n s := by
    unfold predictedDim
    split <;> first | rfl | omega
  rw [hd]
  by_cases hu : n ≤ 15
  · exact Quartic.small_range n s (by omega) hu (small n (by omega) hu)
  exact Schedule.classification hp base (standard_count_check aux two three first second third)
    (mixed_trace tb) n s (by omega)

end Mixed
end TR31
