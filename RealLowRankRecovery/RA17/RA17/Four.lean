module

public import RA17.Clifford.Design
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A five-parameter pencil in size four

The normalized squared-minor inequality is verified by a polynomial identity.
The order-eight orthogonal design then appends any number of nonsingular
blocks, with the same five parameters throughout.
-/

@[expose] public section
noncomputable section
namespace RA17.Four
open Matrix Module

/-- Real coordinates followed by imaginary coordinates, as in the paper. -/
def matrix (x y z s t : ℝ) : Mat 4 :=
  !![x-2*t, y+s,   2*s,   t-z;
     y-s,  -x-2*t, z-t,   2*s;
     2*s,  z+t,    x+2*t, y-s;
     -z-t, 2*s,    y+s,   -x+2*t]

/-- The four increasing triples, in order of deleted index. -/
def rows : Fin 4 → Fin 3 → Fin 4 :=
  ![![1,2,3], ![0,2,3], ![0,1,3], ![0,1,2]]

theorem rows_injective : ∀ i, Function.Injective (rows i) := by
  unfold Function.Injective
  decide

/-- Each three-row, three-column minor enters once, without permutations. -/
def energy (A : Mat 4) : ℝ :=
  ∑ i : Fin 4, ∑ j : Fin 4, (A.submatrix (rows i) (rows j)).det ^ 2

theorem energy_zero {A : Mat 4} (ha : A.rank ≤ 2) : energy A = 0 := by
  have hz (i j : Fin 4) : (A.submatrix (rows i) (rows j)).det = 0 :=
    Matrix.rank_le_iff_forall_det_submatrix_eq_zero.mp ha
      ⟨rows i,rows_injective i⟩ ⟨rows j,rows_injective j⟩
  simp [energy,hz]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 8000 in
theorem sos (x y z s t : ℝ) :
    let p := x^2 + y^2 + z^2
    let q := s^2 + t^2
    2 * energy (matrix x y z s t) - 4 * (p+q)^3 =
      p * (2*p-13*q)^2 + 3*p*q^2 + 356*q^3 + 128*z^2*q*(p+q) := by
  simp [energy,matrix,rows,Matrix.det_fin_three,Fin.sum_univ_succ]
  ring


abbrev Params := Fin 5 → ℝ

set_option maxHeartbeats 1000000 in
def pencil : Params →ₗ[ℝ] Mat 4 where
  toFun v := matrix (v 0) (v 1) (v 2) (v 3) (v 4)
  map_add' u v := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [matrix] <;> ring
  map_smul' t v := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [matrix] <;> ring

theorem energy_lower (v : Params) :
    2 * (∑ i, v i ^ 2)^3 ≤ energy (pencil v) := by
  let p := v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2
  let q := v 3 ^ 2 + v 4 ^ 2
  have hp : 0 ≤ p := by unfold p; positivity
  have hq : 0 ≤ q := by unfold q; positivity
  have hv : (∑ i, v i ^ 2) = p+q := by
    simp [Fin.sum_univ_succ,p,q]; ring
  have hh : 0 ≤ 2 * energy (pencil v) - 4 * (p+q)^3 := by
    change 0 ≤ 2 * energy (matrix (v 0) (v 1) (v 2) (v 3) (v 4)) - 4 * (p+q)^3
    rw [sos]
    positivity
  rw [hv]
  linarith

theorem rank (v : Params) (hv : v ≠ 0) : 3 ≤ (pencil v).rank := by
  by_contra! h
  have he := energy_lower v
  rw [energy_zero (show (pencil v).rank ≤ 2 from by omega)] at he
  have hpos := sumSquares_pos v hv
  exact (not_lt_of_ge he) (by positivity)

theorem injective : Function.Injective pencil := by
  apply (injective_iff_map_eq_zero _).mpr
  intro v h
  by_contra hn
  have h' := rank v hn
  simp [h] at h'

theorem dim : finrank ℝ pencil.range = 5 := by
  rw [LinearMap.finrank_range_of_inj injective, finrank_pi, Fintype.card_fin]

theorem highRank : HighRank 2 pencil.range := by
  rintro _ ⟨v,rfl⟩ h
  exact rank v (by rintro rfl; exact h (map_zero _))

set_option maxHeartbeats 1000000 in
/-- The eleven integer rows, in the order of code/examples/four.json. -/
def readings : Mat 4 →ₗ[ℝ] (Fin 11 → ℝ) where
  toFun A := ![-A 0 1+A 0 2+A 1 0, A 0 3+A 1 2, -A 0 2+A 1 3,
    -A 0 2+A 2 0, A 0 0+2*A 0 3+A 1 1+2*A 2 1, A 1 1+A 2 2,
    -A 0 1+A 0 2+A 2 3, -A 0 0-2*A 0 3-A 1 1+2*A 3 0, -A 0 2+A 3 1,
    -A 0 1+A 3 2, A 0 0+A 3 3]
  map_add' A B := by
    funext i
    fin_cases i <;> simp <;> ring
  map_smul' t A := by
    funext i
    fin_cases i <;> simp <;> ring

def tests : Fin 11 → Mat 4 := probes readings

set_option maxHeartbeats 2500000 in
theorem tests_kernel : LinearMap.ker (measure tests) = pencil.range := by
  rw [tests,measure_probes]
  ext A
  rw [LinearMap.mem_ker]
  constructor
  · intro he
    simp [readings,funext_iff,Fin.forall_fin_succ] at he
    obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩ := he
    refine ⟨![(A 0 0 - A 1 1)/2, A 0 1 - A 0 2/2, -(A 0 0 + A 1 1)/4 - A 0 3,
      A 0 2/2,-(A 0 0 + A 1 1)/4], ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [pencil,matrix] <;> linarith
  · rintro ⟨v,rfl⟩
    funext i
    fin_cases i <;> simp [readings,pencil,matrix] <;> ring

theorem tests_uniform : Uniform 1 tests := by
  rw [uniform_iff_highRank (by decide : 2*1 ≤ 4), tests_kernel]
  exact highRank

theorem mu_4_1 : mu 4 1 ≤ 11 := mu_le ⟨tests,tests_uniform⟩


section Extension
variable {a b k l c r : ℕ}

/-- A full-rank diagonal summand adds its whole size to the guaranteed rank. -/
theorem block_rank (A : Mat a) (B : Mat b) (hb : B.rank = b) :
    A.rank + b ≤ (Matrix.fromBlocks A 0 0 B).rank := by
  obtain ⟨f,g,hfg⟩ := Matrix.le_rank_iff_exists_det_submatrix_ne_zero.mp
      (show A.rank ≤ A.rank from le_rfl)
  have hd : B.det ≠ 0 := by
    rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit,
      ← Matrix.rank_eq_card_iff_mulVec_injective,Fintype.card_fin]
    exact hb
  let R := Sum.map (f : Fin A.rank → Fin a) (id : Fin b → Fin b)
  let C := Sum.map (g : Fin A.rank → Fin a) (id : Fin b → Fin b)
  let T := Matrix.fromBlocks A 0 0 B
  have he : T.submatrix R C = Matrix.fromBlocks (A.submatrix f g) 0 0 B := by
    ext i j
    cases i <;> cases j <;> rfl
  have hn : (T.submatrix R C).det ≠ 0 := by
    rw [he, Matrix.det_fromBlocks_zero₁₂]
    exact mul_ne_zero hfg hd
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit,
    ← Matrix.rank_eq_card_iff_mulVec_injective, Fintype.card_sum, Fintype.card_fin,
    Fintype.card_fin] at hn
  exact hn.symm.le.trans (Matrix.rank_submatrix_le T R C)

/-- Use any k of the l parameters of a larger orthogonal design. -/
def pad (_h : k ≤ l) : (Fin k → ℝ) →ₗ[ℝ] (Fin l → ℝ) where
  toFun v i := if hi : i.val < k then v ⟨i.val,hi⟩ else 0
  map_add' u v := by
    funext i
    by_cases hi : i.val < k <;> simp [hi]
  map_smul' t v := by
    funext i
    by_cases hi : i.val < k <;> simp [hi]

theorem pad_ne_zero (h : k ≤ l) {v : Fin k → ℝ} (hv : v ≠ 0) : pad h v ≠ 0 := by
  intro he
  apply hv
  funext i
  simpa [pad] using congrFun he (Fin.castLE h i)

/-- Direct sum of any k-parameter pencil with an orthogonal design supporting
at least k coordinates. This includes adding a block of size zero. -/
def extend (P : (Fin k → ℝ) →ₗ[ℝ] Mat a) (D : Clifford.Design l b) (h : k ≤ l) :
    (Fin k → ℝ) →ₗ[ℝ] Mat (a+b) where
  toFun v := Matrix.reindexAlgEquiv ℝ ℝ finSumFinEquiv
    (Matrix.fromBlocks (P v) 0 0 (D.pencil (pad h v)))
  map_add' u v := by
    conv_rhs => rw [← map_add, Matrix.fromBlocks_add, add_zero, add_zero]
    simp only [map_add]
  map_smul' t v := by
    conv_rhs => rw [RingHom.id_apply, ← map_smul, Matrix.fromBlocks_smul, smul_zero, smul_zero]
    simp only [map_smul]

theorem extend_rank (P : (Fin k → ℝ) →ₗ[ℝ] Mat a) (D : Clifford.Design l b)
    (h : k ≤ l) {v : Fin k → ℝ} (hv : v ≠ 0) :
    (P v).rank+b ≤ (extend P D h v).rank := by
  change _ ≤ (Matrix.reindexAlgEquiv ℝ ℝ finSumFinEquiv
    (Matrix.fromBlocks (P v) 0 0 (D.pencil (pad h v)))).rank
  rw [Matrix.coe_reindexAlgEquiv, Matrix.rank_reindex]
  exact block_rank _ _ (D.rank _ (pad_ne_zero h hv))

theorem extension_dim (P : (Fin k → ℝ) →ₗ[ℝ] Mat a) (D : Clifford.Design l b)
    (h : k ≤ l) (hc : c ≤ a)
    (hr : ∀ v, v ≠ 0 → a-c+1 ≤ (P v).rank) :
    Attained (a+b) c k := by
  have hk (v : Fin k → ℝ) (hv : v ≠ 0) : a+b-c+1 ≤ (extend P D h v).rank := by
    have := hr v hv
    exact le_trans (by omega) (extend_rank P D h hv)
  have hi : Function.Injective (extend P D h) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro v he
    by_contra hn
    have := hk v hn
    simp [he] at this
  refine ⟨(extend P D h).range, ?_, ?_⟩
  · rintro _ ⟨v,rfl⟩ hne
    exact hk v (by rintro rfl; exact hne (map_zero _))
  · rw [LinearMap.finrank_range_of_inj hi, finrank_pi, Fintype.card_fin]

/-- At fixed corank threshold, a compatible design preserves attainability. -/
theorem attained_add (D : Clifford.Design l b) (hc : c ≤ a)
    (hk : k ≤ l) (hw : Attained a c k) : Attained (a+b) c k := by
  obtain ⟨W,hW,hk'⟩ := hw
  let e : (Fin k → ℝ) ≃ₗ[ℝ] W := LinearEquiv.ofFinrankEq _ _ (by
    rw [finrank_pi, Fintype.card_fin, hk'])
  refine extension_dim (W.subtype.comp e.toLinearMap) D hk hc ?_
  intro v hv
  exact hW _ (e v).property (by
    change ((e v : W) : Mat a) ≠ 0
    intro hz
    exact hv (e.map_eq_zero_iff.mp (Submodule.coe_eq_zero.mp hz)))

/-- The block lift for an optimal space, assuming an adequate design. -/
theorem M_le_M_add (D : Clifford.Design l b) (hc : c ≤ a)
    (hk : M a c ≤ l) : M a c ≤ M (a+b) c := by
  obtain ⟨W,hW,hk'⟩ := attained_add D hc hk (attained_M a c)
  exact hk' ▸ dim_le_M hW

end Extension

/-- The five-variable pencil followed by order-eight blocks on the same inputs. -/
def lifted (l : ℕ) : Params →ₗ[ℝ] Mat (4+8*l) :=
  extend pencil (Clifford.octonionSeed.inflate l) (by decide)

theorem lifted_rank (l : ℕ) (v : Params) (hv : v ≠ 0) :
    3+8*l ≤ (lifted l v).rank :=
  (Nat.add_le_add_right (rank v hv) _).trans
    (extend_rank pencil (Clifford.octonionSeed.inflate l) (by decide) hv)

theorem five_le_M (l : ℕ) : 5 ≤ M (4+8*l) 2 := by
  obtain ⟨W,hW,hk⟩ := extension_dim pencil (Clifford.octonionSeed.inflate l)
    (by decide) (by decide : 2 ≤ 4) rank
  exact hk ▸ dim_le_M hW


/-- Extract pencil coordinates using just five entries of the leading block. -/
def coordinates : Mat 4 →ₗ[ℝ] Params where
  toFun A := ![(A 0 0-A 1 1)/2, A 0 1-A 0 2/2, -(A 0 0+A 1 1)/4-A 0 3,
    A 0 2/2, -(A 0 0 + A 1 1)/4]
  map_add' A B := by
    funext i
    fin_cases i <;> simp <;> ring
  map_smul' t A := by
    funext i
    fin_cases i <;> simp <;> ring

theorem coordinates_pencil (v : Params) : coordinates (pencil v) = v := by
  funext i
  fin_cases i <;> simp [coordinates,pencil,matrix] <;> ring

abbrev Label (b : ℕ) := Fin 11 ⊕ (Fin 4 × Fin b) ⊕ (Fin b × Fin 4) ⊕ (Fin b × Fin b)
abbrev BlockMat (b : ℕ) := Matrix (Fin 4 ⊕ Fin b) (Fin 4 ⊕ Fin b) ℝ

def labelEquiv (b : ℕ) : Label b ≃ Fin ((4+b)^2-5) :=
  Fintype.equivFinOfCardEq (by
    simp only [Label,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
    rw [← Nat.add_sub_cancel (11+(4*b+(b*4+b*b))) 5]
    congr 1
    ring)

section Readouts
variable {b : ℕ} (T : Params →ₗ[ℝ] Mat b)

/-- Read the eleven seed equations and both off-diagonal blocks, then
subtract the lower block that the five seed coordinates predict. -/
def checks : BlockMat b →ₗ[ℝ] (Label b → ℝ) where
  toFun X := Sum.elim (readings X.toBlocks₁₁) (Sum.elim
    (fun ij => X.toBlocks₁₂ ij.1 ij.2) (Sum.elim
    (fun ij => X.toBlocks₂₁ ij.1 ij.2)
    (fun ij => (X.toBlocks₂₂ - T (coordinates X.toBlocks₁₁)) ij.1 ij.2)))
  map_add' X Y := by
    funext i
    rcases i with i | i | i | i
    · exact congrFun (map_add readings X.toBlocks₁₁ Y.toBlocks₁₁) i
    · rfl
    · rfl
    · change (X.toBlocks₂₂+Y.toBlocks₂₂ -
        T (coordinates (X.toBlocks₁₁+Y.toBlocks₁₁))) i.1 i.2 = _
      rw [map_add, map_add, add_sub_add_comm]
      rfl
  map_smul' a X := by
    funext i
    rcases i with i | i | i | i
    · exact congrFun (map_smul readings a X.toBlocks₁₁) i
    · rfl
    · rfl
    · change (a • X.toBlocks₂₂ - T (coordinates (a • X.toBlocks₁₁))) i.1 i.2 = _
      rw [map_smul, map_smul, ← smul_sub]
      rfl

theorem checks_zero (X : BlockMat b) :
    checks T X = 0 ↔ ∃ v : Params, Matrix.fromBlocks (pencil v) 0 0 (T v) = X := by
  constructor
  · intro h
    have ha : readings X.toBlocks₁₁ = 0 := funext fun i => congrFun h (.inl i)
    have hb : X.toBlocks₁₂ = 0 :=
      Matrix.ext fun i j => congrFun h (.inr (.inl (i,j)))
    have hc : X.toBlocks₂₁ = 0 :=
      Matrix.ext fun i j => congrFun h (.inr (.inr (.inl (i,j))))
    have hd : X.toBlocks₂₂ - T (coordinates X.toBlocks₁₁) = 0 :=
      Matrix.ext fun i j => congrFun h (.inr (.inr (.inr (i,j))))
    have hr : X.toBlocks₁₁ ∈ pencil.range := by
      rw [← tests_kernel,tests,measure_probes,LinearMap.mem_ker]
      exact ha
    obtain ⟨v,hv⟩ := hr
    rw [← hv,coordinates_pencil,sub_eq_zero] at hd
    refine ⟨v,?_⟩
    rw [hv,← hb,← hc,← hd,Matrix.fromBlocks_toBlocks]
  · rintro ⟨v,rfl⟩
    have ha : readings (pencil v) = 0 := by
      have hm : pencil v ∈ pencil.range := ⟨v,rfl⟩
      rwa [← tests_kernel,tests,measure_probes,LinearMap.mem_ker] at hm
    funext i
    rcases i with i | i | i | i <;> simp [checks,coordinates_pencil,ha]

def wideMap : Mat (4+b) →ₗ[ℝ] (Fin ((4+b)^2-5) → ℝ) where
  toFun X i := checks T ((Matrix.reindexAlgEquiv ℝ ℝ finSumFinEquiv).symm X)
    ((labelEquiv b).symm i)
  map_add' X Y := by simp only [map_add,Pi.add_apply]; rfl
  map_smul' a X := by simp only [map_smul, Pi.smul_apply]; rfl

theorem wideMap_zero (X : Mat (4+b)) :
    wideMap T X = 0 ↔ ∃ v : Params,
      Matrix.reindexAlgEquiv ℝ ℝ finSumFinEquiv
        (Matrix.fromBlocks (pencil v) 0 0 (T v)) = X := by
  let e : BlockMat b ≃ₐ[ℝ] Mat (4+b) := Matrix.reindexAlgEquiv ℝ ℝ finSumFinEquiv
  have he : wideMap T X = 0 ↔ checks T (e.symm X) = 0 := by
    constructor
    · intro h
      funext i
      have hi := congrFun h (labelEquiv b i)
      change checks T (e.symm X) ((labelEquiv b).symm (labelEquiv b i)) = 0 at hi
      rwa [Equiv.symm_apply_apply] at hi
    · intro h
      exact funext fun i => congrFun h _
  rw [he,checks_zero]
  exact exists_congr fun _ => e.eq_symm_apply

def liftedTests (l : ℕ) : Fin ((4+8*l)^2-5) → Mat (4+8*l) :=
  probes (wideMap ((Clifford.octonionSeed.inflate l).pencil.comp (pad (by decide : 5 ≤ 8))))

theorem lifted_kernel (l : ℕ) : LinearMap.ker (measure (liftedTests l)) = (lifted l).range := by
  ext X
  rw [liftedTests,measure_probes,LinearMap.mem_ker,wideMap_zero]
  rfl

theorem lifted_uniform (l : ℕ) {r : ℕ} (hr : 2*r < 4+8*l) : Uniform r (liftedTests l) := by
  rw [uniform_iff_highRank hr.le,lifted_kernel]
  rintro _ ⟨v,rfl⟩ hn
  have := lifted_rank l v (by rintro rfl; exact hn (map_zero _))
  omega

end Readouts

theorem mu_le_sub_five (l : ℕ) {r : ℕ} (hr : 2*r < 4+8*l) :
    mu (4+8*l) r ≤ (4+8*l)^2-5 :=
  mu_le ⟨liftedTests l,lifted_uniform l hr⟩

theorem mu_12_5 : mu 12 5 ≤ 139 := mu_le_sub_five 1 (by decide)

#print axioms rows_injective
#print axioms energy_zero
#print axioms sos
#print axioms energy_lower
#print axioms rank
#print axioms injective
#print axioms dim
#print axioms highRank
#print axioms tests_kernel
#print axioms tests_uniform
#print axioms mu_4_1
#print axioms block_rank
#print axioms extend_rank
#print axioms extension_dim
#print axioms attained_add
#print axioms M_le_M_add
#print axioms lifted_rank
#print axioms five_le_M
#print axioms coordinates_pencil
#print axioms checks_zero
#print axioms wideMap_zero
#print axioms lifted_kernel
#print axioms lifted_uniform
#print axioms mu_le_sub_five
#print axioms mu_12_5

end RA17.Four
