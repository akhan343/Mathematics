module

public import RA17.Recovery
public import Mathlib.LinearAlgebra.Lagrange

/-!
# A diagonal interpolation kernel at the complex count

On each diagonal of a `c` by `c` matrix interpolate the entries by a polynomial
of degree smaller than the diagonal length. Extend to the corresponding diagonal
of a `d` by `d` matrix by evaluating at consecutive integers. Every occupied
diagonal then has at least `d-c+1` occupied entries. The last such diagonal
exhibits an invertible triangular minor. This is a systematic form of the
standard diagonal Vandermonde construction.
-/

@[expose] public section

noncomputable section

namespace RA17

open Matrix Module Polynomial

namespace Diagonal

variable {c d : ℕ}

/-- Entry number `i` on diagonal `h = column − row`, extended by zero. -/
def read (h : ℤ) : Mat c →ₗ[ℝ] (ℕ → ℝ) where
  toFun X i := if hi : i < c - h.natAbs then
      X ⟨i + (-h).toNat, by omega⟩ ⟨i + h.toNat, by omega⟩ else 0
  map_add' X Y := by funext i; by_cases hi : i < c - h.natAbs <;> simp [hi]
  map_smul' a X := by funext i; by_cases hi : i < c - h.natAbs <;> simp [hi]

/-- The interpolating polynomial of a single diagonal. -/
def poly (h : ℤ) : Mat c →ₗ[ℝ] ℝ[X] :=
  (Lagrange.interpolate (Finset.range (c - h.natAbs)) (fun i : ℕ => (i : ℝ))).comp (read h)

/-- Extend every diagonal separately, with zeros on new diagonals. -/
def extend (c d : ℕ) : Mat c →ₗ[ℝ] Mat d where
  toFun X := Matrix.of fun i j =>
    eval ((min i.val j.val : ℕ) : ℝ) (poly ((j.val : ℤ) - i.val) X)
  map_add' X Y := by ext i j; simp [Polynomial.eval_add]
  map_smul' a X := by ext i j; simp [Polynomial.eval_smul]

theorem extend_apply (X : Mat c) (i j : Fin d) :
    extend c d X i j = eval ((min i.val j.val : ℕ) : ℝ) (poly ((j.val : ℤ) - i.val) X) := rfl

theorem extend_corner (hc : c ≤ d) (X : Mat c) (i j : Fin c) :
    extend c d X (Fin.castLE hc i) (Fin.castLE hc j) = X i j := by
  let h : ℤ := (j.val : ℤ) - i.val
  let t := min i.val j.val
  have ht : t < c - h.natAbs := by dsimp [t, h]; omega
  change eval (t : ℝ) ((Lagrange.interpolate (Finset.range (c - h.natAbs))
    (fun u : ℕ => (u : ℝ))) (read h X)) = _
  rw [Lagrange.eval_interpolate_at_node _ (Set.injOn_of_injective Nat.cast_injective)
    (Finset.mem_range.mpr ht)]
  simp only [read, LinearMap.coe_mk, AddHom.coe_mk, dite_eq_left ht]
  congr 1 <;> apply Fin.ext <;> dsimp [t, h] <;> omega

theorem extend_injective (hc : c ≤ d) : Function.Injective (extend c d) := by
  intro X Y h
  ext i j
  rw [← extend_corner hc X i j, ← extend_corner hc Y i j, h]

/-- An active diagonal has at least `d-c+1` nonzero samples, by interpolation uniqueness. -/
theorem many_samples (hc : c ≤ d) (X : Mat c) (h : ℤ) (hp : poly h X ≠ 0) :
    d - c + 1 ≤ ((Finset.range (d - h.natAbs)).filter
      fun i : ℕ => eval (i : ℝ) (poly h X) ≠ 0).card := by
  let p := poly h X
  let s := Finset.range (d - h.natAbs)
  let z := s.filter (fun i : ℕ => eval (i : ℝ) p = 0)
  have hd : p.degree < ((c - h.natAbs : ℕ) : WithBot ℕ) := by
    have hd' := Lagrange.degree_interpolate_lt (read h X)
      (s := Finset.range (c - h.natAbs)) (v := fun i : ℕ => (i : ℝ))
      (Set.injOn_of_injective Nat.cast_injective)
    rw [Finset.card_range] at hd'
    exact hd'
  have hz : z.card < c - h.natAbs := by
    by_contra! hz
    have hzero := Lagrange.eq_interpolate_of_eval_eq (0 : ℕ → ℝ)
      (s := z) (v := fun i : ℕ => (i : ℝ)) (f := p)
      (Set.injOn_of_injective Nat.cast_injective) (hd.trans_le (WithBot.coe_le_coe.mpr hz))
      (fun _ hi => (Finset.mem_filter.mp hi).2)
    rw [map_zero] at hzero
    exact hp hzero
  have hcard : z.card + (s.filter (fun i : ℕ => eval (i : ℝ) p ≠ 0)).card = s.card :=
    Finset.card_filter_add_card_filter_not (fun i : ℕ => eval (i : ℝ) p = 0)
  change d - c + 1 ≤ (s.filter (fun i : ℕ => eval (i : ℝ) p ≠ 0)).card
  have hs : s.card = d - h.natAbs := Finset.card_range _
  omega

/-- Use the outermost occupied diagonal to extract a triangular minor. -/
theorem highRank (hc : c ≤ d) : HighRank c (extend c d).range := by
  rintro Y ⟨X, rfl⟩ hn
  let Y := extend c d X
  let T := Finset.univ.filter (fun ij : Fin d × Fin d => Y ij.1 ij.2 ≠ 0)
  have hT : T.Nonempty := by
    by_contra h
    apply hn
    ext i j
    exact by_contra fun hne => h ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩⟩
  obtain ⟨⟨i, j⟩, hij, hm⟩ := T.exists_max_image
    (fun ij => (ij.2.val : ℤ) - ij.1.val) hT
  let h : ℤ := (j.val : ℤ) - i.val
  have hmax (u v : Fin d) (hv : Y u v ≠ 0) : (v.val : ℤ) - u.val ≤ h :=
    hm (u, v) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩)
  have hp : poly h X ≠ 0 := by
    intro he
    apply (Finset.mem_filter.mp hij).2
    change eval ((min i.val j.val : ℕ) : ℝ) (poly h X) = 0
    rw [he, eval_zero]
  let s := (Finset.range (d - h.natAbs)).filter fun i : ℕ => eval (i : ℝ) (poly h X) ≠ 0
  have hl (u : s) : u.val < d - h.natAbs :=
    Finset.mem_range.mp (Finset.mem_filter.mp u.property).1
  let row : s → Fin d := fun u => ⟨u.val + (-h).toNat, by have := hl u; omega⟩
  let col : s → Fin d := fun u => ⟨u.val + h.toNat, by have := hl u; omega⟩
  have htri : (Y.submatrix row col).IsLowerTriangular := by
    intro u v huv
    change u.val < v.val at huv
    by_contra hz
    have := hmax (row u) (col v) hz
    dsimp only [row, col] at this
    omega
  have hdet : (Y.submatrix row col).det ≠ 0 := by
    rw [Matrix.det_of_isLowerTriangular _ htri]
    apply Finset.prod_ne_zero_iff.mpr
    intro u _
    rw [Matrix.submatrix_apply]
    change extend c d X (row u) (col u) ≠ 0
    rw [extend_apply, show ((col u).val : ℤ) - (row u).val = h from by
      dsimp only [row, col]; omega, show min (row u).val (col u).val = u.val from by
      dsimp only [row, col]; omega]
    exact (Finset.mem_filter.mp u.property).2
  have hle := Matrix.rank_submatrix_le Y row col
  rw [Matrix.rank_of_det_ne_zero hdet, Fintype.card_coe] at hle
  exact (many_samples hc X h hp).trans hle


/-- Positions outside the initial square. These index the measurements. -/
abbrev Outside (c d : ℕ) :=
  {ij : Fin d × Fin d // ¬ (ij.1.val < c ∧ ij.2.val < c)}

theorem card_outside (hc : c ≤ d) : Fintype.card (Outside c d) = d ^ 2 - c ^ 2 := by
  let e : {ij : Fin d × Fin d // ij.1.val < c ∧ ij.2.val < c} ≃ (Fin c × Fin c) :=
    { toFun := fun ij => (⟨_, ij.property.1⟩, ⟨_, ij.property.2⟩)
      invFun := fun ij => ⟨(Fin.castLE hc ij.1, Fin.castLE hc ij.2), ij.1.isLt, ij.2.isLt⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  unfold Outside
  rw [Fintype.card_subtype_compl, Fintype.card_congr e]
  simp [sq]

/-- Restriction to the top left square. -/
def corner (hc : c ≤ d) : Mat d →ₗ[ℝ] Mat c where
  toFun X := X.submatrix (Fin.castLE hc) (Fin.castLE hc)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Unexplained entries outside the top left corner after diagonal interpolation. -/
def residual (hc : c ≤ d) : Mat d →ₗ[ℝ] Mat d :=
  LinearMap.id - (extend c d).comp (corner hc)

/-- Collect the residual entries in any specified enumeration of the outside positions. -/
def collect (hc : c ≤ d) (e : Fin (d ^ 2 - c ^ 2) ≃ Outside c d) :
    Mat d →ₗ[ℝ] (Fin (d ^ 2 - c ^ 2) → ℝ) where
  toFun X i := residual hc X (e i).val.1 (e i).val.2
  map_add' X Y := by funext i; rw [map_add]; rfl
  map_smul' a X := by funext i; rw [map_smul]; rfl

/-- An explicit list of `d²−c²` trace measurements, up to permutation. -/
def tests (hc : c ≤ d) : Fin (d ^ 2 - c ^ 2) → Mat d :=
  probes (collect hc (Fintype.equivFinOfCardEq (card_outside hc)).symm)

theorem collect_ker (hc : c ≤ d) (e : Fin (d ^ 2 - c ^ 2) ≃ Outside c d) :
    LinearMap.ker (collect hc e) = (extend c d).range := by
  ext X
  rw [LinearMap.mem_ker]
  constructor
  · intro h
    refine ⟨corner hc X, ?_⟩
    ext i j
    by_cases hij : i.val < c ∧ j.val < c
    · exact extend_corner hc (corner hc X) ⟨i.val, hij.1⟩ ⟨j.val, hij.2⟩
    · let z : Outside c d := ⟨(i, j), hij⟩
      have hz := congrFun h (e.symm z)
      change residual hc X (e (e.symm z)).val.1 (e (e.symm z)).val.2 = 0 at hz
      rw [e.apply_symm_apply] at hz
      exact (sub_eq_zero.mp (show X i j - extend c d (corner hc X) i j = 0 from hz)).symm
  · rintro ⟨Y, rfl⟩
    have h : corner hc (extend c d Y) = Y := Matrix.ext (extend_corner hc Y)
    funext i
    change (extend c d Y - extend c d (corner hc (extend c d Y))) _ _ = 0
    rw [h, sub_self]
    rfl

theorem tests_kernel (hc : c ≤ d) :
    LinearMap.ker (measure (tests hc)) = (extend c d).range := by
  rw [tests, measure_probes, collect_ker]

theorem tests_uniform {r : ℕ} (h : 2 * r ≤ d) :
    Uniform r (tests (Nat.sub_le d (2 * r))) := by
  rw [uniform_iff_highRank h, tests_kernel]
  exact highRank (Nat.sub_le _ _)

end Diagonal

theorem sq_le_M {c d : ℕ} (hc : c ≤ d) : c ^ 2 ≤ M d c := by
  have h := dim_le_M (Diagonal.highRank hc)
  rw [LinearMap.finrank_range_of_inj (Diagonal.extend_injective hc), dim_mat] at h
  exact h

theorem mu_le_complex {d r : ℕ} (h : 2 * r ≤ d) :
    mu d r ≤ d ^ 2 - (d - 2 * r) ^ 2 := by
  rcases h.eq_or_lt with he | hl
  · rw [he, Nat.sub_self, Nat.zero_pow (by decide : 0 < 2), Nat.sub_zero]
    exact mu_le_sq d r
  · rw [mu_eq_sq_sub_M hl]
    exact Nat.sub_le_sub_left (sq_le_M (Nat.sub_le _ _)) _

#print axioms Diagonal.extend_corner
#print axioms Diagonal.extend_injective
#print axioms Diagonal.many_samples
#print axioms Diagonal.highRank
#print axioms Diagonal.tests_kernel
#print axioms Diagonal.tests_uniform
#print axioms sq_le_M
#print axioms mu_le_complex

end RA17
