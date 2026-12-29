module

public import TR31.GeometryFourProjection
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# A small characteristic-zero witness for the three variations

Take the chosen frame in the first summand of a four plus four splitting.
In the other three frames, the lower blocks are the identity and the upper
blocks are diagonal with slopes 0, 1, and (2,3,4,5). Three mixed exterior
coordinates distinguish the three differences of projections.
-/

@[expose] public section
noncomputable section

namespace TR31.Four
open Module exteriorPower

def pairs : Fin 3 → Pair := ![(0,1),(0,2),(1,2)]

def probe {R : Type} [CommRing R] (x : Xs R) : Matrix (Fin 3) (Fin 3) R :=
  Matrix.of fun i j => entry x i.castSucc (pairs j)

theorem map_probe {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (x : Xs R) :
    f (probe x).det = (probe (f ∘ x)).det := by
  rw [RingHom.map_det]
  congr 1
  ext i j
  exact map_entry _ _ _ _

private def slope (i : Fin 3) (a : P) : ℚ :=
  ![0, 1, (2 : ℚ) + a.val] i

private def witness : Xs ℚ := fun t =>
  let i := t.1
  let j := t.2.2
  let b := idx.symm t.2.1
  Sum.elim (fun a => if a = j then Fin.cases 1 (fun k => slope k a) i else 0)
    (fun a => if a = j then Fin.cases 0 (fun _ => 1) i else 0) b

private theorem top_zero (j a : P) :
    v witness 0 j (idx (.inl a)) = if a = j then 1 else 0 := by
  simp [v, witness]

private theorem bot_zero (j a : P) :
    v witness 0 j (idx (.inr a)) = 0 := by
  simp [v, witness]

private theorem top_succ (r : Fin 3) (j a : P) :
    v witness r.succ j (idx (.inl a)) = if a = j then slope r a else 0 := by
  simp [v, witness]

private theorem bot_succ (r : Fin 3) (j a : P) :
    v witness r.succ j (idx (.inr a)) = if a = j then 1 else 0 := by
  simp [v, witness]

private def gap (t : Pair) (i : P) := slope t.1 i - slope t.2 i

private theorem det_witness (t : Pair) : (B witness t).det = ∏ i, gap t i := by
  have h : B witness t = Matrix.fromBlocks (Matrix.diagonal (slope t.1))
      (Matrix.diagonal (slope t.2)) (1 : Matrix P P ℚ) 1 := by
    ext (a|a) (j|j) <;>
      simp [B, block, top_succ, bot_succ, Matrix.diagonal_apply, Matrix.one_apply]
  rw [h, Matrix.det_fromBlocks_one₂₂, Matrix.mul_one, Matrix.diagonal_sub, Matrix.det_diagonal]
  rfl

private theorem test_variation (t : Pair) (i : P) (w : P → V ℚ) :
    test ℚ i (variation ℚ (scaled witness t) w) =
      (B witness t).det ^ 3 * w i (idx (.inr i)) := by
  let d := (B witness t).det
  unfold test variation
  rw [map_sum, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · rw [alternatingMapToDual_apply_ιMulti]
    simp only [LinearMap.proj_apply]
    let c := fun b => w i (query i b)
    have h : Matrix.of (fun a b => Function.update (scaled witness t) i (w i) a (query i b)) =
        (d • (1 : Matrix P P ℚ)).updateRow i c := by
      ext a b
      by_cases ha : a = i
      · subst a
        simp [c]
      · by_cases hb : b = i
        · subst b
          simp [ha, query, scaled, bot_zero]
        · by_cases hab : a = b <;>
            simp [ha, hb, query, scaled, top_zero, d, hab, Ne.symm]
    rw [h, ← Matrix.det_transpose, ← Matrix.updateCol_transpose, Matrix.transpose_smul,
      Matrix.transpose_one, ← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec,
      Matrix.adjugate_smul, Matrix.adjugate_one, Matrix.smul_mulVec, Matrix.one_mulVec]
    simp [c, query, P, d]
  · intro l _ hl
    rw [alternatingMapToDual_apply_ιMulti]
    apply Matrix.det_eq_zero_of_row_eq_zero i
    intro b
    by_cases hb : b = i <;> simp [Ne.symm hl, query, hb, scaled, top_zero, bot_zero]

private theorem projection_slope (t : Pair) (i : P) (r : Fin 3) (h : P → Q)
    (hh : ∀ j, block witness t (h j) = v witness r.succ j) :
    projected witness t h i (idx (.inl i)) = slope r i * projected witness t h i (idx (.inr i)) := by
  unfold projected
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [hh, top_succ, bot_succ]
  by_cases he : i = b <;> simp [he, mul_comm]

private theorem projection_difference (t : Pair) (i : P) :
    gap t i * (projected witness t Sum.inl i (idx (.inr i)) -
      projected witness t Sum.inr i (idx (.inr i))) = 2 * (B witness t).det := by
  have hu := congrFun (sum_projected witness t i) (idx (.inl i))
  have hl := congrFun (sum_projected witness t i) (idx (.inr i))
  rw [Pi.add_apply, scaled, top_zero, ite_eq_left rfl, mul_one,
    projection_slope t i t.1 Sum.inl (fun _ => rfl),
    projection_slope t i t.2 Sum.inr (fun _ => rfl)] at hu
  rw [Pi.add_apply, scaled, bot_zero, mul_zero] at hl
  rw [← hu, eq_neg_of_add_eq_zero_left hl]
  unfold gap
  ring

private theorem entry_witness (i : P) (t : Pair) (h : gap t i ≠ 0) :
    entry witness i t = 2 * (∏ j, gap t j)^4 / gap t i := by
  unfold entry overlap
  rw [map_sub, test_variation, test_variation, ← mul_sub, eq_div_iff h,
    mul_assoc, mul_comm _ (gap t i), projection_difference, det_witness]
  ring

theorem exists_probe : ∃ x : Xs ℂ, (probe x).det ≠ 0 := by
  refine ⟨algebraMap ℚ ℂ ∘ witness, ?_⟩
  rw [← map_probe]
  apply (map_ne_zero _).mpr
  rw [Matrix.det_fin_three]
  simp only [probe, Matrix.of_apply]
  have hg : ∀ i j : Fin 3, gap (pairs j) i.castSucc ≠ 0 := by
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [pairs, gap, slope]
  have he (i j : Fin 3) := entry_witness i.castSucc (pairs j) (hg i j)
  simp only [he, Fin.prod_univ_four]
  norm_num [pairs, gap, slope]

end TR31.Four

