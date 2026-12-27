module
public import RA18.SphereEqualNorm
public import RA18.Dual
@[expose] public section

/-! Orthogonal completion and exact transfer of non-strict and strict selection. -/
open Matrix Finset RA18.NearTetra
noncomputable section
namespace RA18.Sphere
set_option maxHeartbeats 1600000
set_option linter.style.longLine false

variable {n r k : ℕ} {s : Bool} {U : Frame (Fin n) r} {V : Frame (Fin n) k}

def Complement (U : Frame (Fin n) r) (V : Frame (Fin n) k) := U*Uᵀ+V*Vᵀ=1

lemma Complement.symm (h : Complement U V) : Complement V U := by
  rw [Complement,add_comm]
  exact h

theorem completion (hn : n=r+k) (hu : ortho U) : ∃ V : Frame (Fin n) k, ortho V ∧ Complement U V := by
  obtain ⟨C,hC,ho⟩ := kernel_frame U (show r+k ≤ Fintype.card (Fin n) by simp [hn])
  let V := normalizeFrame C
  have hv : Vᵀ*V=1 := normalized hC
  have ht : Uᵀ*V=0 := by unfold V normalizeFrame; rw [← Matrix.mul_assoc,ho,Matrix.zero_mul]
  have hs : Vᵀ*U=0 := by simpa using congrArg Matrix.transpose ht
  let e : Fin n ≃ Fin r ⊕ Fin k := Fintype.equivOfCardEq (by simp [hn])
  refine ⟨V,hv,?_⟩
  rw [Complement,← fromCols_mul_fromRows,fromCols_mul_fromRows_eq_one_comm e,
    fromRows_mul_fromCols,hu,ht,hs,hv,fromBlocks_one]

lemma Complement.length (h : Complement U V) (hn : n=r+k) (hp : 0 < n)
    (hu : EqualLength U) : EqualLength V := by
  intro i
  have he : U i ⬝ᵥ U i + V i ⬝ᵥ V i = 1 := by
    have hh := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M i i) h
    simpa [Matrix.mul_apply,dotProduct] using hh
  have h0 : (0:ℝ)<n := by exact_mod_cast hp
  have h1 : (n:ℝ)=r+k := by exact_mod_cast hn
  rw [hu] at he
  field_simp at he ⊢
  linarith only [he,h1]

lemma Gate.transpose {B : Frame (Fin k) k} (h : Gate n s B) : Gate n s Bᵀ := by
  refine ⟨floor_transpose h.1,fun hs v hv => ?_⟩
  have hd := isUnit_iff_ne_zero.mpr (floor_iff_inverse.mp h.1).1
  let u := B⁻¹ *ᵥ v
  have he : B *ᵥ u=v := by rw [show u=B⁻¹ *ᵥ v from rfl,mulVec_mulVec,mul_nonsing_inv _ hd,one_mulVec]
  have hx : u ≠ 0 := fun hh => hv (by rw [← he,hh,mulVec_zero])
  have hp := h.2 hs u hx
  rw [he] at hp
  have ht : (Bᵀ *ᵥ v) ⬝ᵥ u=v ⬝ᵥ v := by rw [mulVec_transpose,← dotProduct_mulVec,he]
  have hh : ((Bᵀ *ᵥ v) ⬝ᵥ u)^2 ≤ ((Bᵀ *ᵥ v) ⬝ᵥ (Bᵀ *ᵥ v))*(u ⬝ᵥ u) :=
    by simpa only [dotProduct,sq] using sum_mul_sq_le_sq_mul_sq univ (Bᵀ *ᵥ v) u
  rw [ht] at hh
  have hn : Bᵀ *ᵥ v ≠ 0 := by
    intro hn
    rw [hn,zero_dotProduct] at ht
    exact (self_pos hv).ne ht
  apply lt_of_mul_lt_mul_right _ (self_pos hv).le
  linarith only [hh,mul_lt_mul_of_pos_left hp (self_pos hn)]

def part (U : Frame (Fin n) r) (e : Fin k ↪ Fin n) := U.submatrix e id

lemma Complement.pull (h : Complement U V) (e : Fin k ↪ Fin n) (y : Fin k → ℝ) :
    ((part U e)ᵀ *ᵥ y) ⬝ᵥ ((part U e)ᵀ *ᵥ y) +
    ((rows V e)ᵀ *ᵥ y) ⬝ᵥ ((rows V e)ᵀ *ᵥ y) = y ⬝ᵥ y := by
  have hg : part U e * (part U e)ᵀ + rows V e * (rows V e)ᵀ = 1 := by
    ext i j
    have hh := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M (e i) (e j)) h
    rw [Matrix.add_apply,Matrix.one_apply]
    simpa only [Matrix.add_apply,Matrix.one_apply,e.injective.eq_iff,part,rows,Matrix.submatrix_apply,Matrix.mul_apply,Matrix.transpose_apply,id_eq] using hh
  rw [← gram_eval,← gram_eval,transpose_transpose,transpose_transpose,← dotProduct_add,
    ← add_mulVec,hg,one_mulVec]

lemma partition (hn : n=r+k) (e : Fin k ↪ Fin n) (h : ortho U) :
    ∃ f : Fin r ↪ Fin n, ∀ x, (part U e *ᵥ x) ⬝ᵥ (part U e *ᵥ x) +
      (rows U f *ᵥ x) ⬝ᵥ (rows U f *ᵥ x) = x ⬝ᵥ x := by
  classical
  let S := univ.map e
  have hc : Fintype.card (Sᶜ : Finset (Fin n)) = r := by
    rw [Fintype.card_coe,Finset.card_compl]
    simp [S,hn]
  let E := (Fintype.equivFinOfCardEq hc).symm
  let f : Fin r ↪ Fin n := E.toEmbedding.trans (Function.Embedding.subtype _)
  refine ⟨f,fun x => ?_⟩
  let w := fun i => (U *ᵥ x) i*(U *ᵥ x) i
  have h1 : (part U e *ᵥ x) ⬝ᵥ (part U e *ᵥ x) = ∑ i ∈ S, w i := by
    rw [show S=univ.map e from rfl,sum_map]; rfl
  have h2 : (rows U f *ᵥ x) ⬝ᵥ (rows U f *ᵥ x) = ∑ i ∈ Sᶜ, w i := by
    rw [← sum_coe_sort]
    exact Equiv.sum_comp E (fun i => w i.val)
  rw [h1,h2,sum_add_sum_compl]
  exact norm_eq h x

lemma scalar_complement {N X Y Z L K : ℝ} (hn : 1 < N) (hx : 0 ≤ X) (hy : 0 ≤ Y)
    (hs : Y+Z=X) (hp : L+K=Y) (hc : Y^2 ≤ L*X) (hl : Y ≤ N*K)
    (ht : s=true → 0 < Y → Y < N*K) :
    X ≤ N*Z ∧ (s=true → 0 < X → X < N*Z) := by
  rcases hy.eq_or_lt with hy|hy
  · have he : X=Z := by linarith only [hs,hy]
    rw [← he]
    exact ⟨le_mul_of_one_le_left hx hn.le,fun _ h => lt_mul_of_one_lt_left h hn⟩
  have hg : N*L ≤ (N-1)*Y := by linarith only [hl,congrArg (N*·) hp]
  have hm := mul_le_mul_of_nonneg_left hc (by linarith only [hn] : 0 ≤ N)
  have he := congrArg (fun a : ℝ => N*Y*a) hs
  constructor
  · apply le_of_mul_le_mul_right _ hy
    linarith only [hm,he,mul_le_mul_of_nonneg_right hg hx]
  intro h hv
  have hg' : N*L < (N-1)*Y := by linarith only [ht h hy,congrArg (N*·) hp]
  apply lt_of_mul_lt_mul_right _ hy.le
  linarith only [hm,he,mul_lt_mul_of_pos_right hg' hv]

theorem Complement.transfer (h : Complement U V) (hn : n=r+k) (hp : 1 < n)
    (hu : ortho U) (hv : Selected s V) : Selected s U := by
  obtain ⟨e,he⟩ := hv
  obtain ⟨f,hf⟩ := partition hn e hu
  have aux (x) : x ⬝ᵥ x ≤ (n:ℝ)*((rows U f *ᵥ x) ⬝ᵥ (rows U f *ᵥ x)) ∧
      (s=true → 0 < x ⬝ᵥ x → x ⬝ᵥ x < (n:ℝ)*((rows U f *ᵥ x) ⬝ᵥ (rows U f *ᵥ x))) := by
    let y := part U e *ᵥ x
    let v := (part U e)ᵀ *ᵥ y
    have hc : (v ⬝ᵥ x)^2 ≤ (v ⬝ᵥ v)*(x ⬝ᵥ x) :=
      by simpa only [dotProduct,sq] using sum_mul_sq_le_sq_mul_sq univ v x
    have hy : v ⬝ᵥ x=y ⬝ᵥ y := by unfold v; rw [mulVec_transpose,← dotProduct_mulVec]
    rw [hy] at hc
    exact scalar_complement (by exact_mod_cast hp) (self_nn _) (self_nn y) (hf x) (h.pull e y) hc
      (he.transpose.1 y) (fun hs hpos => he.transpose.2 hs y (by intro hz; simp [hz] at hpos))
  exact ⟨f,fun x => (aux x).1,fun hs x hx => (aux x).2 hs (self_pos hx)⟩

#print axioms completion
#print axioms Complement.transfer
end RA18.Sphere
