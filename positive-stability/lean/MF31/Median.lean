module

public import MF31.Defs
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Tactic

/-!
# A nonvanishing filling for the action of the three matrix segments

The sign criterion of Fiedler and Pták gives one coordinate with matching
strict signs on each pair. The median respects all three pairwise tests.
-/
@[expose] public section

namespace MF31
open Matrix

noncomputable section
variable {n : ℕ}
local notation "Vec" => Fin n → ℝ
local notation "Mat" => Matrix (Fin n) (Fin n) ℝ

private theorem vertices {A B : Mat} (h : IsP A)
    (hb : ∀ i, B i = A i ∨ B i = (1 : Mat) i) : 0 < B.det := by
  classical
  let S := Finset.univ.filter (fun i => B i = A i)
  have eq (i : Fin n) : i ∈ S ↔ B i = A i := by simp [S]
  have out (i : Fin n) (hi : i ∉ S) : B i = (1 : Mat) i :=
    (hb i).resolve_left ((eq i).not.mp hi)
  have tri (i : Fin n) (hi : i ∉ S) (j : Fin n) (hj : j ∈ S) : B i j = 0 := by
    have hij : i ≠ j := by rintro rfl; contradiction
    simp [out i hi, hij]
  have inside : toSquareBlockProp B (fun i => i ∈ S) =
      A.submatrix (Subtype.val : S → Fin n) Subtype.val := by
    ext i j
    exact congrFun ((eq i).mp i.property) j
  have outside : toSquareBlockProp B (fun i => i ∉ S) = 1 := by
    ext i j
    change B i j = _
    simp [out i i.property, Matrix.one_apply, Subtype.ext_iff]
  rw [twoBlockTriangular_det B (fun i => i ∈ S) tri, inside, outside, det_one, mul_one]
  have hm : 0 < A.principalMinor S := by
    by_cases hs : S.Nonempty
    · exact h S hs
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs, principalMinor_empty]
      exact zero_lt_one
  rw [principalMinor_def] at hm
  convert! hm using 2

private theorem blends {A : Mat} (h : IsP A) (S : Finset (Fin n)) (B : Mat)
    (inside : ∀ i ∈ S, ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 < a+b ∧
      B i = a • A i + b • (1 : Mat) i)
    (outside : ∀ i ∉ S, B i = A i ∨ B i = (1 : Mat) i) : 0 < B.det := by
  induction S using Finset.induction_on generalizing B with
  | empty => exact vertices h fun i => outside i (by simp)
  | @insert i S hi ih =>
    have hp (v : Vec) (hv : v = A i ∨ v = (1 : Mat) i) :
        0 < (B.updateRow i v).det := by
      apply ih
      · intro j hj
        have hji : j ≠ i := by rintro rfl; contradiction
        rw [updateRow_ne hji]
        exact inside j (Finset.mem_insert_of_mem hj)
      · intro j hj
        by_cases hji : j = i
        · subst j
          rw [updateRow_self]
          exact hv
        · rw [updateRow_ne hji]
          exact outside j (by simp [hji,hj])
    obtain ⟨a,b,ha,hb,hs,hrow⟩ := inside i (Finset.mem_insert_self i _)
    have p := hp (A i) (Or.inl rfl)
    have q := hp ((1 : Mat) i) (Or.inr rfl)
    rw [← Matrix.updateRow_eq_self B i, hrow, det_updateRow_add,
      det_updateRow_smul, det_updateRow_smul]
    rcases ha.eq_or_lt with rfl|ha'
    · simpa using mul_pos (show 0 < b by linarith) q
    · exact add_pos_of_pos_of_nonneg (mul_pos ha' p) (mul_nonneg hb q.le)

private theorem coefficients {u v : ℝ} (h : u * v ≤ 0) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 < a+b ∧ a*v + b*u = 0 := by
  rcases lt_trichotomy u 0 with hu|hu|hu
  · have hv := nonneg_of_mul_nonpos_right h hu
    exact ⟨-u,v,by linarith,hv,by linarith,by ring⟩
  · exact ⟨0,1,le_rfl,zero_le_one,by norm_num,by simp [hu]⟩
  · have hv := nonpos_of_mul_nonpos_right h hu
    exact ⟨u,-v,hu.le,by linarith,by linarith,by ring⟩

theorem IsP.sign {A : Mat} (h : IsP A) (x : Vec) (hx : x ≠ 0) :
    ∃ i, 0 < x i * (A *ᵥ x) i := by
  by_contra! bad
  choose a b ha hb hs he using fun i => coefficients (bad i)
  let B : Mat := Matrix.of fun i => a i • A i + b i • (1 : Mat) i
  have hp : 0 < B.det := blends h Finset.univ B
    (fun i _ => ⟨a i,b i,ha i,hb i,hs i,rfl⟩) (by simp)
  apply hp.ne'
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  refine ⟨x,hx,?_⟩
  funext i
  change (a i • A i + b i • (1 : Mat) i) ⬝ᵥ x = 0
  rw [add_dotProduct, smul_dotProduct, smul_dotProduct]
  change a i * (A *ᵥ x) i + b i * ((1 : Mat) *ᵥ x) i = 0
  rw [one_mulVec]
  exact he i

namespace Median

def med (a b c : ℝ) := max (min a b) (max (min a c) (min b c))
def center (A : Mat) (x : Vec) : Vec := fun i =>
  med (x i) ((A *ᵥ x) i) (((A*A) *ᵥ x) i)

def point (A : Mat) (x : Vec) (a b c : ℝ) : Vec :=
  a • x + b • (A *ᵥ x) + c • ((A*A) *ᵥ x)

def cone (A : Mat) (x : Vec) (a b c t : ℝ) : Vec :=
  (1-t) • point A x a b c + t • center A x

theorem cone_zero (A : Mat) (x : Vec) (a b c : ℝ) :
    cone A x a b c 0 = point A x a b c := by simp [cone]

theorem cone_one (A : Mat) (x : Vec) (a b c : ℝ) :
    cone A x a b c 1 = center A x := by simp [cone]

theorem cone_continuous (A : Mat) :
    Continuous fun p : (Fin n → ℝ) × ℝ × ℝ × ℝ × ℝ =>
      cone A p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 := by
  apply continuous_pi
  intro i
  simp only [cone, point, center, med, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.mulVec, dotProduct]
  fun_prop

private theorem linear_pos {a b u v : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hs : a+b=1) (hu : 0 < u) (hv : 0 < v) : 0 < a*u+b*v := by
  rcases ha.eq_or_lt with rfl | h
  · simpa using mul_pos (show 0 < b by linarith) hv
  · exact add_pos_of_pos_of_nonneg (mul_pos h hu) (mul_nonneg hb hv.le)

private theorem edge_ne {a b t u v w : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hs : a+b=1) (ht : t ∈ Set.Icc (0:ℝ) 1) (huv : 0 < u*v) :
    (1-t)*(a*u+b*v) + t * med u v w ≠ 0 := by
  rcases mul_pos_iff.mp huv with ⟨hu,hv⟩|⟨hu,hv⟩
  · exact (linear_pos (sub_nonneg.mpr ht.2) ht.1 (by ring) (linear_pos ha hb hs hu hv)
      ((lt_min hu hv).trans_le (le_max_left _ _))).ne'
  · have hm : med u v w < 0 :=
      max_lt (lt_of_le_of_lt (min_le_left _ _) hu)
        (max_lt (lt_of_le_of_lt (min_le_left _ _) hu) (lt_of_le_of_lt (min_le_left _ _) hv))
    have hp := linear_pos (sub_nonneg.mpr ht.2) ht.1 (by ring)
      (linear_pos ha hb hs (neg_pos.mpr hu) (neg_pos.mpr hv)) (neg_pos.mpr hm)
    linarith

theorem cone_ne_zero (A : Mat) (h : IsP2 A) (x : Vec) (hx : x ≠ 0)
    (a b c t : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hs : a+b+c=1)
    (edge : a = 0 ∨ b = 0 ∨ c = 0) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    cone A x a b c t ≠ 0 := by
  intro he
  have eq (i : Fin n) := congrFun he i
  simp only [cone, point, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, center] at eq
  rcases edge with rfl | rfl | rfl
  · have hn : A *ᵥ x ≠ 0 := by
      obtain ⟨i,hi⟩ := h.1.sign x hx
      intro hz
      simp [hz] at hi
    obtain ⟨i,hi⟩ := h.1.sign _ hn
    rw [Matrix.mulVec_mulVec] at hi
    have m (u v w : ℝ) : med u v w = med v w u := by
      unfold med
      rw [min_comm v u, min_comm w u]
      simp only [max_assoc, max_comm]
    apply edge_ne (w := x i) hb hc (by linarith) ht hi
    simpa only [zero_mul, zero_add, m (x i)] using eq i
  · obtain ⟨i,hi⟩ := h.2.sign x hx
    have m (u v w : ℝ) : med u v w = med u w v := by
      unfold med
      rw [min_comm w v]
      exact max_left_comm _ _ _
    apply edge_ne (w := (A *ᵥ x) i) ha hc (by linarith) ht hi
    specialize eq i
    rw [m] at eq
    simpa only [zero_mul, add_zero] using eq
  · obtain ⟨i,hi⟩ := h.1.sign x hx
    apply edge_ne (w := ((A*A) *ᵥ x) i) ha hb (by linarith) ht hi
    simpa only [zero_mul, add_zero] using eq i

end Median
end
end MF31
