module
public import RA18.HalfDefs
@[expose] public section
open Matrix Finset
noncomputable section
namespace RA18.Half
variable {D J : ℕ} {B : ℝ}

theorem extract {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (h : FlatAt D B) (hi : Fintype.card ι = 2*D) (hk : Fintype.card κ = D)
    (A : Matrix ι κ ℝ) (ho : Aᵀ * A = 1) (hf : ∀ i, (A * Aᵀ) i i = 1/2) :
    ∃ S : Finset ι, S.card = D ∧ ∀ x : κ → ℝ, x ⬝ᵥ x ≤ 2*B * ∑ i ∈ S, ((A *ᵥ x) i)^2 := by
  let f := (Fintype.equivFinOfCardEq hi).symm
  let g := (Fintype.equivFinOfCardEq hk).symm
  let V := A.submatrix f g
  have hv : ortho V := by
    unfold ortho V
    rw [transpose_submatrix,submatrix_mul_equiv,ho]
    ext i j
    simp [Matrix.one_apply]
  have he (i) : (V * Vᵀ) i i = 1/2 := by
    unfold V
    rw [transpose_submatrix,submatrix_mul_equiv]
    exact hf _
  obtain ⟨e,hw⟩ := h _ hv he
  refine ⟨univ.map (e.trans f.toEmbedding), by simp,fun x => ?_⟩
  have h1 : (x ∘ g) ⬝ᵥ (x ∘ g) = x ⬝ᵥ x := g.sum_comp (fun i => x i * x i)
  have h2 (j) : (rows V e *ᵥ (x ∘ g)) j = (A *ᵥ x) (f (e j)) :=
    g.sum_comp (fun i => A (f (e j)) i * x i)
  specialize hw (x ∘ g)
  rw [h1] at hw
  rw [sum_map]
  simpa only [dotProduct,h2,sq,Function.Embedding.trans_apply,Equiv.coe_toEmbedding] using hw

private theorem pred (h : FlatAt (D+1) B) (hb : 0 < B) : FlatAt D B := by
  intro U ho hu
  let V : Matrix Bool Unit ℝ := Matrix.of fun _ _ => Real.sqrt (1/2)
  have hv : Vᵀ * V = 1 := by
    ext i j
    simp [V,Matrix.mul_apply,←sq,Real.sq_sqrt]
  have hd (i) : (V * Vᵀ) i i = 1/2 := by
    simp [V,Matrix.mul_apply,←sq,Real.sq_sqrt]
  let A := Matrix.fromBlocks U 0 0 V
  have ha : Aᵀ * A = 1 := by
    simp [A,fromBlocks_transpose,fromBlocks_multiply,hv,show Uᵀ * U = 1 from ho,fromBlocks_one]
  have hf (i) : (A * Aᵀ) i i = 1/2 := by
    rcases i with i|i <;> simp [A,fromBlocks_transpose,fromBlocks_multiply,hu,hd]
  obtain ⟨S,hS,hx⟩ := extract h (by simp; omega) (by simp) A ha hf
  have hc : S.toLeft.card + S.toRight.card = D+1 := by
    rw [← card_disjSum,toLeft_disjSum_toRight,hS]
  have hs (u : Fin D → ℝ) (v : Unit → ℝ) :
      u ⬝ᵥ u + v ⬝ᵥ v ≤ 2*B *
      ((∑ i ∈ S.toLeft, ((U *ᵥ u) i)^2) + ∑ i ∈ S.toRight, ((V *ᵥ v) i)^2) := by
    have hh := hx (Sum.elim u v)
    rw [← toLeft_disjSum_toRight (u := S),sum_disjSum] at hh
    simpa [dotProduct,Fintype.sum_sum_type,A,fromBlocks_mulVec,Function.comp_def] using hh
  have hr : 0 < S.toRight.card := by
    by_contra! hn
    have he := card_eq_zero.mp (show S.toRight.card = 0 by omega)
    have hh := hs 0 (fun _ => 1)
    norm_num [he,dotProduct] at hh
  have hbp : 0 < 2*B := by positivity
  have hcap : Captures (signals U) D (2*B)⁻¹ := by
    refine ⟨S.toLeft,by omega,fun u => ?_⟩
    apply (inv_mul_le_iff₀ hbp).mpr
    have he : ∑ i, (signals U i u)^2 = u ⬝ᵥ u := by
      simpa only [dotProduct,sq,signals] using norm_eq ho u
    rw [he]
    simpa [signals] using hs u 0
  obtain ⟨e,he⟩ := matrix_capture ho (by simp; omega) hcap
  exact ⟨e,fun x => (inv_mul_le_iff₀ hbp).mp (he x)⟩

theorem pad (h : FlatAt J B) (hb : 0 < B) (hd : D ≤ J) : FlatAt D B := by
  induction hd with
  | refl => exact h
  | step _ ih => exact ih (pred h hb)

#print axioms pad
end RA18.Half
