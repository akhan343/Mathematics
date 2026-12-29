module
public import RA17.Recovery
public import Mathlib.LinearAlgebra.Matrix.Reindex
/-! Transport and synchronization of high minimum-rank spaces. -/
@[expose] public section
noncomputable section
namespace RA17.Transport
open Matrix Module
variable {d e k c b t : ℕ}

theorem le_M_iff : k ≤ M d c ↔
    ∃ P : (Fin k → ℝ) →ₗ[ℝ] Mat d, ∀ x, x ≠ 0 → d-c+1 ≤ (P x).rank := by
  constructor
  · intro hk
    obtain ⟨W,hW,h⟩ := attained_M d c
    have hr : finrank ℝ (Fin k → ℝ) ≤ finrank ℝ W := by
      rw [h,finrank_pi,Fintype.card_fin]; exact hk
    obtain ⟨P,hP⟩ := finrank_le_iff_exists_linearMap.mp hr
    refine ⟨W.subtype.comp P,fun x hx => hW _ (P x).property ?_⟩
    change W.subtype (P x) ≠ 0
    rw [← map_zero W.subtype, Ne, W.subtype_injective.eq_iff, ← map_zero P, hP.eq_iff]
    exact hx
  · rintro ⟨P,hP⟩
    have hi : Function.Injective P := by
      apply (injective_iff_map_eq_zero _).mpr
      intro x h
      by_contra hx
      have hh := hP x hx
      simp [h] at hh
    have hg : HighRank c P.range := by
      rintro _ ⟨x,rfl⟩ h
      exact hP x (by rintro rfl; exact h (map_zero _))
    simpa only [LinearMap.finrank_range_of_inj hi,finrank_pi,Fintype.card_fin] using dim_le_M hg

/-- Left and right coordinate maps for padding and cropping. -/
def take (h : d ≤ e) : Matrix (Fin d) (Fin e) ℝ :=
  (1 : Mat e).submatrix (Fin.castLE h) id

def put (h : d ≤ e) : Matrix (Fin e) (Fin d) ℝ :=
  (1 : Mat e).submatrix id (Fin.castLE h)

theorem take_put (h : d ≤ e) : take h * put h = 1 := by
  unfold take put
  rw [← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id, one_mul,
    Matrix.submatrix_one _ (Fin.castLE_injective h)]

def crop (h : d ≤ e) : Mat e →ₗ[ℝ] Mat d where
  toFun X := take h * X * put h
  map_add' X Y := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' t X := by rw [Matrix.mul_smul, Matrix.smul_mul]; rfl

def pad (h : d ≤ e) : Mat d →ₗ[ℝ] Mat e where
  toFun X := put h * X * take h
  map_add' X Y := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' t X := by rw [Matrix.mul_smul, Matrix.smul_mul]; rfl

theorem crop_loss (h : d ≤ e) (X : Mat e) : X.rank ≤ (crop h X).rank + 2*(e-d) := by
  have h1 := Matrix.rank_mul_le (take h) (put h)
  rw [take_put,Matrix.rank_one,Fintype.card_fin,le_min_iff] at h1
  have h2 := Matrix.rank_mul_ge (take h) X
  have h3 := Matrix.rank_mul_ge (take h * X) (put h)
  rw [Fintype.card_fin] at h2 h3
  change X.rank ≤ (take h * X * put h).rank + _
  omega

theorem pad_rank (h : d ≤ e) (X : Mat d) : (pad h X).rank = X.rank := by
  have hr : crop h (pad h X) = X := by
    change take h * (put h * X * take h) * put h = X
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, take_put, one_mul,
      Matrix.mul_assoc,take_put,mul_one]
  apply le_antisymm
  · exact (Matrix.rank_mul_le_left (put h * X) (take h)).trans (Matrix.rank_mul_le_right _ _)
  · have hp : (crop h (pad h X)).rank ≤ (pad h X).rank :=
      (Matrix.rank_mul_le_left (take h * pad h X) (put h)).trans (Matrix.rank_mul_le_right _ _)
    rw [hr] at hp
    exact hp

/-- Increasing allowed corank by one per unit distance never decreases
the available dimension. -/
theorem nearby (he : b ≤ e) (h : c + (d-e) + (e-d) ≤ b) : M d c ≤ M e b := by
  obtain ⟨P,hP⟩ := le_M_iff.mp (show M d c ≤ M d c from le_rfl)
  apply le_M_iff.mpr
  rcases le_total d e with hl|hl
  · refine ⟨(pad hl).comp P,fun x hx => ?_⟩
    rw [LinearMap.comp_apply,pad_rank]
    have := hP x hx
    omega
  · refine ⟨(crop hl).comp P,fun x hx => ?_⟩
    rw [LinearMap.comp_apply]
    have hh := hP x hx
    have := crop_loss hl (P x)
    omega

theorem block_lower (X : Mat d) (Y : Mat e) :
    X.rank + Y.rank ≤ (Matrix.fromBlocks X 0 0 Y).rank := by
  obtain ⟨f,g,hX⟩ := Matrix.le_rank_iff_exists_det_submatrix_ne_zero.mp
    (show X.rank ≤ X.rank from le_rfl)
  obtain ⟨u,v,hY⟩ := Matrix.le_rank_iff_exists_det_submatrix_ne_zero.mp
    (show Y.rank ≤ Y.rank from le_rfl)
  let i := Sum.map (f : Fin X.rank → Fin d) (u : Fin Y.rank → Fin e)
  let j := Sum.map (g : Fin X.rank → Fin d) (v : Fin Y.rank → Fin e)
  let Z := Matrix.fromBlocks X 0 0 Y
  have hs : Z.submatrix i j = Matrix.fromBlocks (X.submatrix f g) 0 0 (Y.submatrix u v) := by
    ext a b
    cases a <;> cases b <;> rfl
  have h : (Z.submatrix i j).det ≠ 0 := by
    rw [hs,Matrix.det_fromBlocks_zero₁₂]
    exact mul_ne_zero hX hY
  have hl := Matrix.rank_submatrix_le Z i j
  rw [Matrix.rank_of_det_ne_zero h,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin] at hl
  exact hl

def sync (P : (Fin k → ℝ) →ₗ[ℝ] Mat d) (Q : (Fin k → ℝ) →ₗ[ℝ] Mat e) :
    (Fin k → ℝ) →ₗ[ℝ] Mat (d+e) where
  toFun x := Matrix.reindexAlgEquiv ℝ ℝ finSumFinEquiv (Matrix.fromBlocks (P x) 0 0 (Q x))
  map_add' x y := by rw [map_add,map_add,← map_add (Matrix.reindexAlgEquiv ℝ ℝ _),Matrix.fromBlocks_add,add_zero,add_zero]
  map_smul' t x := by
    rw [map_smul,map_smul,RingHom.id_apply,← map_smul (Matrix.reindexAlgEquiv ℝ ℝ _),Matrix.fromBlocks_smul,smul_zero,smul_zero]

/-- Two pencils sharing parameters add their minimum rank guarantees. -/
theorem synchronize (hc : 1 ≤ c) (hb : 1 ≤ b) :
    min (M d c) (M e b) ≤ M (d+e) (c+b-1) := by
  obtain ⟨P,hP⟩ := le_M_iff.mp (min_le_left (M d c) (M e b))
  obtain ⟨Q,hQ⟩ := le_M_iff.mp (min_le_right (M d c) (M e b))
  refine le_M_iff.mpr ⟨sync P Q, fun x hx => ?_⟩
  change _ ≤ (Matrix.reindex finSumFinEquiv finSumFinEquiv
    (Matrix.fromBlocks (P x) 0 0 (Q x))).rank
  rw [Matrix.rank_reindex]
  have h1 := hP x hx
  have h2 := hQ x hx
  exact le_trans (by omega) (block_lower _ _)

#print axioms le_M_iff
#print axioms crop_loss
#print axioms pad_rank
#print axioms nearby
#print axioms block_lower
#print axioms synchronize

end RA17.Transport
