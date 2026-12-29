module
public import FR11.RotationFour

/-!
# No infinitesimal rotational symmetry with eleven measurements in dimension seven

For a nonzero skew matrix M, the family cannot be closed under the
infinitesimal action A ↦ Mᵀ A + A M unless it has at least twelve rows.
-/

@[expose] public section
noncomputable section
namespace FR11.Rotation
open Fan Module Matrix

abbrev InputMatrix := Matrix (Fin 7) (Fin 7) ℝ
variable {m : ℕ} {A : Family ℝ 7 m} {M : InputMatrix} {S : Module.End ℝ (Vec m)}

theorem fixed (h : Mᵀ = -M) : ∃ z : Vec 7, z ≠ 0 ∧ M.mulVecLin z = 0 := by
  have hd : M.det = 0 := by
    have he := congrArg Matrix.det h
    rw [det_transpose,det_neg,Fintype.card_fin] at he
    norm_num at he
    linarith
  have hk : M.mulVecLin.ker ≠ ⊥ := by
    intro he
    have hi : Function.Injective M.mulVec := LinearMap.ker_eq_bot.mp he
    exact ((isUnit_iff_isUnit_det _).mp (mulVec_injective_iff_isUnit.mp hi)).ne_zero hd
  obtain ⟨z,hz,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  exact ⟨z,hn,hz⟩

theorem normalize (h : Mᵀ = -M) (hn : M ≠ 0) :
    ∃ c : ℝ, mode (c • M.mulVecLin) 1 ≠ ⊥ ∧
      mode (c • M.mulVecLin) 1 ⊔ low (c • M.mulVecLin) = ⊤ := by
  let K := Mᴴ * M
  have hp : K.PosSemidef := posSemidef_conjTranspose_mul_self M
  let H := hp.isHermitian
  let v := H.eigenvectorBasis
  let w := H.eigenvalues
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ w Finset.univ_nonempty
  have hw (j : Fin 7) : 0 ≤ w j := hp.eigenvalues_nonneg j
  have hw' (j : Fin 7) : w j ≤ w i := hi j (Finset.mem_univ _)
  have hi' : 0 < w i := by
    by_contra! hle
    have hzero : RCLike.ofReal ∘ w = (fun _ => (0 : ℝ)) := by
      funext j
      rw [Function.comp_apply,le_antisymm ((hw' j).trans hle) (hw j),RCLike.ofReal_zero]
    apply hn
    apply Matrix.conjTranspose_mul_self_eq_zero.mp
    change K = 0
    rw [H.spectral_theorem,hzero,diagonal_zero,map_zero]
  let c := (Real.sqrt (w i))⁻¹
  let T := c • M.mulVecLin
  have hc : c^2 * w i = 1 := by
    unfold c; rw [inv_pow,Real.sq_sqrt hi'.le,inv_mul_cancel₀ hi'.ne']
  have hm (j : Fin 7) : (v j).ofLp ∈ mode T (c^2*w j) := by
    have he : K *ᵥ (v j).ofLp = w j • (v j).ofLp := H.mulVec_eigenvectorBasis j
    rw [mem]
    simp only [T,LinearMap.smul_apply,map_smul,Matrix.mulVecLin_apply,mulVec_mulVec]
    rw [show M * M = -K from by
      unfold K; rw [conjTranspose_eq_transpose_of_trivial,h,neg_mul,neg_neg],
      neg_mulVec,he]
    module
  refine ⟨c,?_,?_⟩
  · have hm' := hm i
    rw [hc] at hm'
    intro hz
    rw [show mode T 1 = ⊥ from hz,Submodule.mem_bot,WithLp.ofLp_eq_zero] at hm'
    exact v.toBasis.ne_zero i hm'
  · apply eq_top_iff.mpr
    intro x _
    have hx := congrArg WithLp.ofLp (v.sum_repr (WithLp.toLp 2 x))
    rw [WithLp.ofLp_sum] at hx
    rw [show x = _ from hx.symm]
    apply Submodule.sum_mem
    intro j _
    rw [WithLp.ofLp_smul]
    apply Submodule.smul_mem
    have hj : c^2 * w j ≤ 1 :=
      (mul_le_mul_of_nonneg_left (hw' j) (sq_nonneg c)).trans_eq hc
    rcases lt_or_eq_of_le hj with hj|hj
    · exact Submodule.mem_sup_right (Submodule.subset_span
        ⟨_,mul_nonneg (sq_nonneg c) (hw j),hj,hm j⟩)
    · have hh := hm j
      rw [hj] at hh
      exact Submodule.mem_sup_left hh

theorem lower (hs : ∀ j, (A j).IsHermitian) (hr : Retrieves A)
    (h : Mᵀ = -M) (hn : M ≠ 0) (he : Equivariant A M.mulVecLin S) : 12 ≤ m := by
  obtain ⟨c,ht,hc⟩ := normalize h hn
  obtain ⟨z,hz,hf⟩ := fixed h
  apply obstruction hs hr (S := c • S) _ ht hc hz
  · rw [LinearMap.smul_apply,hf,smul_zero]
  intro x y
  rw [LinearMap.smul_apply,he,smul_add,LinearMap.smul_apply,LinearMap.smul_apply,
    map_smul,LinearMap.smul_apply,map_smul]

#print axioms normalize
#print axioms lower

end FR11.Rotation
