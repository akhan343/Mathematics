module
public import SP03.RayRatio
public import SP03.FlagCotangent
public import SP03.RankTwo

/-! Independent descriptions of the quantity in (14.6) using levels of the critical distance. The final numerical count in rank four is a target. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Ray
open Matrix Gauge.Plane.Pole

open Flags
set_option maxRecDepth 30000
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 17000

variable {m : ℕ} {D : ComplexMat m} {t : ℂ}

theorem pair_total (j : Joint D t) (hm : 0<m) :
    Nat.card (Slice D 0 t)=2*edDegree m :=
  (Nat.card_congr (generic_level j hm).some).trans (Nat.card_fin _)

theorem exceptional_total (j : Joint D t) {Z : ComplexMat m} (c : central D Z) :
    Nat.card (Slice D (value D Z) t)+dropAt m Z.rank=2*edDegree m := by
  obtain ⟨n,⟨f⟩,k⟩ := exceptional_level j c
  rw [Nat.card_congr f,Nat.card_fin,k]

def criticalNumber (D : ComplexMat m) (t : ℂ) :=
  Nat.card {Z // RationalCritical D t Z}

theorem ratio_total (j : Joint D t) (hm : 0<m) :
    criticalNumber D t+2^m=2*edDegree m := by
  obtain ⟨n,⟨f⟩,k⟩ := ratio_count j hm
  rw [criticalNumber,Nat.card_congr f,Nat.card_fin,k]

theorem low_ranks {A : ComplexMat 1} {B : ComplexMat 2} {C : ComplexMat 3} {u v w : ℂ}
    (i : Joint A u) (j : Joint B v) (k : Joint C w) :
    criticalNumber A u=6 ∧ criticalNumber B v=44 ∧ criticalNumber C w=1080 := by
  have x := ratio_total i (by decide)
  have y := ratio_total j (by decide)
  have z := ratio_total k (by decide)
  rw [rank_one_degree] at x
  rw [rank_two_degree] at y
  rw [Triple.Triangle.ed_three] at z
  omega

variable {U : ComplexMat 4}

theorem signed_total (j : Joint U t) (v : Choices U) :
    (criticalNumber U t : ℤ) = 46352 + 2 * (4*index v 3-index v 4) := by
  have e := ratio_total j (by decide)
  have f := measured j.independent v
  omega

theorem odd_total (j : Joint U t) {w : Odd.Recursion.Weights 3}
    (i : AlgebraicIndependent ℚ w) :
    criticalNumber U t = 4336 + 4 * Odd.Recursion.remainder w := by
  have e := ratio_total j (by decide)
  have f := Odd.Recursion.degree i
  rw [show 3+1=4 by decide,Triple.Triangle.ed_three] at f
  omega

theorem integral_iff_level (j : Joint U t) (v : Choices U) :
    Merge.Integral v ↔ Nat.card (Slice U 0 t)=62784 := by
  rw [Merge.Pack.integral_iff_degree j.independent,generic_iff_degree,pair_total j (by decide)]
  omega

theorem integral_iff_ratio (j : Joint U t) (v : Choices U) :
    Merge.Integral v ↔ criticalNumber U t=62768 := by
  rw [Merge.Pack.integral_iff]
  have e := signed_total j v
  omega

end SP03.Series.Ray
end
