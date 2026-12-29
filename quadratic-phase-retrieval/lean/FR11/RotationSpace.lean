module
public import FR11.Rotation

/-! # The orthogonal symmetry group of the real measurement span -/

@[expose] public section
noncomputable section
namespace FR11.Rotation
open Fan Module Matrix
open scoped Matrix.Norms.Elementwise

variable {m : ℕ} {A : Family ℝ 7 m} {M P Q : InputMatrix}

def space (A : Family ℝ 7 m) := Submodule.span ℝ (Set.range A)

theorem span_lower (hs : ∀ j, (A j).IsHermitian) (hr : Retrieves A)
    (h : Mᵀ = -M) (hn : M ≠ 0)
    (he : ∀ X ∈ space A, Mᵀ * X + X * M ∈ space A) : 12 ≤ m := by
  have hm (j : Fin m) : ∃ c : Vec m, ∑ i, c i • A i = Mᵀ * A j + A j * M :=
    (Submodule.mem_span_range_iff_exists_fun ℝ).mp (he _ (Submodule.subset_span ⟨j,rfl⟩))
  choose c hc using hm
  let C : Matrix (Fin m) (Fin m) ℝ := Matrix.of c
  apply lower hs hr h hn (S := C.mulVecLin)
  intro x y
  funext j
  have hz := congrArg (fun X : InputMatrix => x ⬝ᵥ (X *ᵥ y)) (hc j)
  simp only [sum_mulVec,smul_mulVec,dotProduct_sum,dotProduct_smul,smul_eq_mul,
    add_mulVec,dotProduct_add,← mulVec_mulVec] at hz
  rw [dotProduct_mulVec x Mᵀ,vecMul_transpose] at hz
  exact hz

variable (A) in
def group : Set InputMatrix :=
  {P | Pᵀ * P = 1 ∧ P * Pᵀ = 1 ∧ ∀ X ∈ space A, Pᵀ * X * P ∈ space A}

theorem inverse_mem (hp : P ∈ group A) (X : InputMatrix) (hx : X ∈ space A) :
    P * X * Pᵀ ∈ space A := by
  let f : space A →ₗ[ℝ] space A :=
    (((LinearMap.mulRight ℝ P).comp (LinearMap.mulLeft ℝ Pᵀ)).comp (space A).subtype).codRestrict
      (space A) (fun x => hp.2.2 _ x.property)
  have he (x : space A) : P * (f x).val * Pᵀ = x.val := by
    change P * (Pᵀ * x.val * P) * Pᵀ = _
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hp.2.1,Matrix.one_mul,Matrix.mul_assoc,hp.2.1,
      Matrix.mul_one]
  have hi : Function.Injective f := by
    intro x y hh
    apply Subtype.ext
    rw [←he x,←he y,hh]
  obtain ⟨x,hx'⟩ := LinearMap.surjective_of_injective hi ⟨X,hx⟩
  have h := he x
  rw [hx'] at h
  change P * X * Pᵀ = x.val at h
  rw [h]
  exact x.property

theorem quotient_mem (hp : P ∈ group A) (hq : Q ∈ group A) :
    P * Qᵀ ∈ group A := by
  unfold group
  simp only [Set.mem_ofPred_eq,transpose_mul,transpose_transpose]
  refine ⟨?_,?_,?_⟩
  · rw [Matrix.mul_assoc,←Matrix.mul_assoc Pᵀ,hp.1,Matrix.one_mul,hq.2.1]
  · rw [Matrix.mul_assoc,←Matrix.mul_assoc Qᵀ,hq.1,Matrix.one_mul,hp.2.1]
  intro X hx
  rw [Matrix.mul_assoc Q Pᵀ,←Matrix.mul_assoc,Matrix.mul_assoc Q]
  exact inverse_mem hq _ (hp.2.2 _ hx)

theorem group_closed (A : Family ℝ 7 m) : IsClosed (group A) := by
  rw [show group A = {P : InputMatrix | Pᵀ * P = 1} ∩
      ({P : InputMatrix | P * Pᵀ = 1} ∩ ⋂ X ∈ space A, {P : InputMatrix | Pᵀ * X * P ∈ space A}) by
    ext P; simp [group]]
  apply IsClosed.inter
  · exact isClosed_eq (continuous_id.matrix_transpose.matrix_mul continuous_id) continuous_const
  apply IsClosed.inter
  · exact isClosed_eq (continuous_id.matrix_mul continuous_id.matrix_transpose) continuous_const
  apply isClosed_iInter
  intro X
  apply isClosed_iInter
  intro _
  exact (space A).isClosed_of_finiteDimensional.preimage
    ((continuous_id.matrix_transpose.matrix_mul continuous_const).matrix_mul continuous_id)

theorem group_compact (A : Family ℝ 7 m) : IsCompact (group A) := by
  apply (isCompact_closedBall (0 : InputMatrix) 1).of_isClosed_subset (group_closed A)
  intro P hp
  rw [Metric.mem_closedBall,dist_zero_right,Matrix.norm_le_iff zero_le_one]
  intro i j
  have he := congrArg (fun X : InputMatrix => X i i) hp.2.1
  change ∑ k, P i k * P i k = (1 : InputMatrix) i i at he
  rw [Matrix.one_apply_eq] at he
  have hle := Finset.single_le_sum (f := fun k => P i k * P i k)
    (fun _ _ => mul_self_nonneg _) (Finset.mem_univ j)
  rw [Real.norm_eq_abs,abs_le]
  constructor <;> nlinarith

#print axioms span_lower
#print axioms group_compact

end FR11.Rotation
