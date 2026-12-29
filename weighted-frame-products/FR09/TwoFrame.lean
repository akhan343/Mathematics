module
public import FR09.TwoCounts
import Mathlib.Tactic

/-!
# The two-core construction

Each core partitions ordered pairs into three relations. We use coefficients
on the nine product relations to form two commuting matrices. The nine
weighted correlation sums are entries of the sum of their row Gram matrices.
-/
@[expose] public section
noncomputable section
open Matrix
namespace FR09.Two

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {W : Matrix ι ι ℂ} {V : Matrix κ κ ℂ} {m n : ℕ}

private def label (W : Matrix ι ι ℂ) (V : Matrix κ κ ℂ) (x y : ι × κ) : Idx :=
  (rel W x.1 y.1, rel V x.2 y.2)

omit [Fintype ι] [Fintype κ] in
private theorem label_zero (W : Matrix ι ι ℂ) (V : Matrix κ κ ℂ) (x y : ι × κ) :
    label W V x y = 0 ↔ x = y := by
  simp [label,Prod.ext_iff,rel_zero]

private theorem label_rev (hw : SkewCore W) (hv : SkewCore V) (x y : ι × κ) :
    label W V y x = opp (label W V x y) := by
  exact Prod.ext (rel_rev hw _ _) (rel_rev hv _ _)

private theorem product_intersection (hw : SkewCore W) (hv : SkewCore V)
    (hm : Fintype.card ι = 4*m+3) (hn : Fintype.card κ = 4*n+3)
    (x y : ι × κ) (f : Idx → Idx → ℂ) :
    (∑ z, f (label W V x z) (label W V y z)) =
      ∑ i, ∑ j, (weight m n (label W V x y) i j : ℂ) * f i j := by
  let g (i j : Fin 3) := ∑ z, f (i,rel V x.2 z) (j,rel V y.2 z)
  have hg (i j : Fin 3) : g i j =
      ∑ u, ∑ v, (count n (rel V x.2 y.2) u v : ℂ) * f (i,u) (j,v) :=
    intersection hv hn x.2 y.2 (fun u v => f (i,u) (j,v))
  rw [Fintype.sum_prod_type]
  change (∑ z, g (rel W x.1 z) (rel W y.1 z)) = _
  rw [intersection hw hm x.1 y.1 g]
  simp only [hg, Fintype.sum_prod_type, weight, label, Nat.cast_mul, Finset.mul_sum, mul_assoc]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]

private theorem count_symmetry (m : ℕ) (t i j : Fin 3) :
    count m t i (rev j) = count m t j (rev i) := by
  fin_cases t <;> fin_cases i <;> fin_cases j <;> rfl

private theorem weight_symmetry (m n : ℕ) (t i j : Idx) :
    weight m n t i (opp j) = weight m n t j (opp i) :=
  congrArg₂ Nat.mul (count_symmetry m t.1 i.1 j.1) (count_symmetry n t.2 i.2 j.2)

private def table (W : Matrix ι ι ℂ) (V : Matrix κ κ ℂ) (a : Idx → ℂ) :
    Matrix (ι × κ) (ι × κ) ℂ :=
  Matrix.of fun x y => a (label W V x y)

private theorem table_adjoint (hw : SkewCore W) (hv : SkewCore V) (a : Idx → ℂ) :
    (table W V a)ᴴ = table W V (fun i => star (a (opp i))) := by
  ext x y
  simp only [conjTranspose_apply,table,of_apply,label_rev hw hv x y]

private theorem table_mul (hw : SkewCore W) (hv : SkewCore V)
    (hm : Fintype.card ι = 4*m+3) (hn : Fintype.card κ = 4*n+3)
    (a b : Idx → ℂ) (x y : ι × κ) :
    (table W V a * table W V b) x y =
      ∑ i, ∑ j, (weight m n (label W V x y) i (opp j) : ℂ) * (a i * b j) := by
  simp only [Matrix.mul_apply,table,of_apply]
  conv_lhs =>
    enter [2,z]
    rw [label_rev hw hv y z]
  rw [product_intersection hw hv hm hn x y (fun i j => a i * b (opp j))]
  apply Finset.sum_congr rfl
  intro i _
  apply Fintype.sum_equiv (Equiv.neg Idx)
  intro j
  change _ = (weight m n (label W V x y) i (opp (opp j)) : ℂ) * (a i * b (opp j))
  rw [show opp (opp j) = j by simp [opp,rev]]

private theorem table_comm (hw : SkewCore W) (hv : SkewCore V)
    (hm : Fintype.card ι = 4*m+3) (hn : Fintype.card κ = 4*n+3) (a b : Idx → ℂ) :
    table W V a * table W V b = table W V b * table W V a := by
  ext x y
  rw [table_mul hw hv hm hn, table_mul hw hv hm hn, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [weight_symmetry, mul_comm (a j)]

private theorem gram_diag {I : Type} [Fintype I] [DecidableEq I] (A B : Matrix I I ℂ)
    (hd : ∀ x, A x x = 0) (ha : ∀ x z, x ≠ z → ‖A x z‖ = 1) (hb : ∀ x z, ‖B x z‖ = 1)
    (x : I) : (A*Aᴴ + B*Bᴴ) x x = 2 * (Fintype.card I : ℂ) - 1 := by
  have hA (z : I) : A x z * star (A x z) = 1 - if x = z then 1 else 0 := by
    by_cases he : x = z
    · simp [he,hd]
    · rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, ha x z he]
      simp [he]
  have hB (z : I) : B x z * star (B x z) = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hb]
    simp
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    hA, hB, Finset.sum_sub_distrib]
  simp
  ring

private theorem gram_entry (hw : SkewCore W) (hv : SkewCore V)
    (hm : Fintype.card ι = 4*m+3) (hn : Fintype.card κ = 4*n+3)
    (a b : Idx → ℂ) (x y : ι × κ) :
    (table W V a * (table W V a)ᴴ + table W V b * (table W V b)ᴴ) x y =
      total m n a b (label W V x y) := by
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, table,
    Matrix.of_apply, ← Finset.sum_add_distrib]
  exact product_intersection hw hv hm hn x y (fun i j => a i * star (a j) + b i * star (b j))

/-- Any two skew cores with the specified sizes realize the same nine
relation counts. Vanishing of the eight off-diagonal weighted correlations
is enough for the original frame problem. -/
theorem frame {m n : ℕ} (hp : HasSkew (4*m+3)) (hq : HasSkew (4*n+3))
    {a b : Idx → ℂ} (ha : Good a b) (hz : ∀ t : Idx, t ≠ 0 → total m n a b t = 0) :
    ExistsETF ((4*m+3)*(4*n+3)) := by
  obtain ⟨G,_,_,W,hm,hw⟩ := hp
  obtain ⟨H,_,_,V,hn,hv⟩ := hq
  let A := table W V a
  let B := table W V b
  have hadj : Aᴴ = A := by
    unfold A
    rw [table_adjoint hw hv]
    simp [ha.reflection]
  have hd (x : G × H) : A x x = 0 := by
    change a (label W V x x) = 0
    rw [(label_zero W V x x).mpr rfl, ha.zero]
  have hA (x y : G × H) (hne : x ≠ y) : ‖A x y‖ = 1 :=
    ha.unitA _ (mt (label_zero W V x y).mp hne)
  have hB (x y : G × H) : ‖B x y‖ = 1 := ha.unitB _
  have comm := table_comm hw hv hm hn
  have hcomm : Bᴴ * A = A * Bᴴ := by
    unfold B
    rw [table_adjoint hw hv]
    exact comm _ _
  have hnorm : Bᴴ * B = B * Bᴴ := by
    unfold B
    rw [table_adjoint hw hv]
    exact comm _ _
  have hc : Conference (block A B) := by
    apply (block_iff hadj hd hA hB (comm _ _) hcomm hnorm).mpr
    conv_lhs =>
      lhs
      rhs
      rw [← hadj]
    ext x y
    by_cases he : x = y
    · subst y
      rw [gram_diag A B hd hA hB]
      simp
    · have h := (gram_entry hw hv hm hn a b x y).trans
        (hz _ (mt (label_zero W V x y).mp he))
      simpa [A,B,he] using h
  exact hc.existsETF (Nat.mul_pos (by omega) (by omega))
    (by simp [Fintype.card_prod,hm,hn,two_mul])

end FR09.Two
