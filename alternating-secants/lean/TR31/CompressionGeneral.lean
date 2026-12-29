module

public import TR31.CompressionCurve

/-!
# Common compression for arbitrary linear flattenings of alternating tensors

No equivariance or bound on the dimensions of the matrices is assumed.
See the discussion in the accompanying note for the prior Waring barriers.
-/

@[expose] public section
noncomputable section
namespace TR31.Compression
open Matrix MvPolynomial Module Set.powersetCard

variable {p N r k b : ℕ} {ι κ : Type}

def affineValue (y : Fin (N-p) → ℂ) (i : Fin N) : Pol (N-p) ℂ :=
  (∑ j, (C (y j) + X j) * C (node i ^ j.val)) + C (node i ^ (N-p))

lemma affineValue_eval (y z : Fin (N-p) → ℂ) (i : Fin N) :
    eval z (affineValue (p := p) y i) = value (p := p) (y+z) i := by
  simp [affineValue,value]

lemma affineValue_degree (y : Fin (N-p) → ℂ) (i : Fin N) :
    (affineValue (p := p) y i).totalDegree ≤ 1 := by
  refine (totalDegree_add _ _).trans (max_le (totalDegree_finsetSum_le ?_) ?_)
  · intro j _
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C,add_zero]
    exact (totalDegree_add _ _).trans (by simp)
  · rw [totalDegree_C]; omega

def affineMinor (y : Fin (N-p) → ℂ) (I : Rows p N) : Pol (N-p) ℂ :=
  (∏ j, affineValue (p := p) y (ofFinEmbEquiv.symm I j)) * C (minorWeight I)

lemma affineMinor_eval (y z : Fin (N-p) → ℂ) (I : Rows p N) :
    eval z (affineMinor y I) = plucker p N (sample p N (y+z)) I := by
  simp only [affineMinor,map_mul,map_prod,eval_C,affineValue_eval,sample_coord]

lemma affineMinor_degree (y : Fin (N-p) → ℂ) (I : Rows p N) :
    (affineMinor y I).totalDegree ≤ p := by
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C,add_zero]
  refine (totalDegree_finsetProd _ _).trans ?_
  simpa using Finset.sum_le_sum (s := Finset.univ)
    (fun (j : Fin p) _ => affineValue_degree (p := p) y (ofFinEmbEquiv.symm I j))

theorem sample_polynomial (L : Wedge p N →ₗ[ℂ] Matrix ι κ ℂ) (y : Fin (N-p) → ℂ) :
    ∃ M : Matrix ι κ (Pol (N-p) ℂ), (∀ i j, (M i j).totalDegree ≤ p) ∧
      ∀ z, M.map (eval z) = L (sample p N (y+z)) := by
  refine ⟨Matrix.of fun i j => ∑ I : Rows p N, affineMinor y I * C (L (unitWedge I) i j),?_,?_⟩
  · intro i j
    refine totalDegree_finsetSum_le fun I _ => (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C,add_zero]
    exact affineMinor_degree _ _
  · intro z
    rw [expand_wedge (sample p N (y+z)),map_sum]
    ext i j
    simp [affineMinor_eval,Matrix.sum_apply]

variable [Fintype ι] [Fintype κ]

omit [Fintype ι] in
theorem compression_of_samples (L : Wedge p N →ₗ[ℂ] Matrix ι κ ℂ)
    (U : Submodule ℂ (κ → ℂ)) (V : Submodule ℂ (ι → ℂ))
    (h : ∀ z, Compresses U V (L (sample p N z))) (w : Wedge p N) :
    Compresses U V (L w) := by
  intro v hv
  rw [expand_wedge w,map_sum,Matrix.sum_mulVec]
  refine V.sum_mem fun I _ => ?_
  obtain ⟨z,hz⟩ := unitWedge_eq_smul I
  rw [hz,map_smul,map_smul,smul_mulVec,smul_mulVec]
  exact V.smul_mem _ (V.smul_mem _ (h _ v hv))

/-- One pair of subspaces works for every matrix in the entire image. -/
theorem common (L : Wedge p N →ₗ[ℂ] Matrix ι κ ℂ)
    (hr : ∀ x ∈ cone p N, (L x).rank ≤ r) (hs : p = k+b+1) :
    ∃ (U : Submodule ℂ (κ → ℂ)) (V : Submodule ℂ (ι → ℂ)),
      Fintype.card κ - finrank ℂ U ≤ r*(N-p+b).choose b ∧
      finrank ℂ V ≤ r*(N-p+k).choose k ∧ ∀ w, Compresses U V (L w) := by
  subst p
  obtain ⟨U,V,hU,hV,h⟩ := polynomial_compression (k := k) (b := b)
    (fun z => L (sample _ _ z)) (sample_polynomial L) (fun _ => hr _ (sample_mem_cone _))
  exact ⟨U,V,hU,hV,compression_of_samples L U V h⟩

def bound (p N : ℕ) : ℕ :=
  (N-p+p/2).choose (p/2) + (N-p+(p-1)/2).choose ((p-1)/2)

/-- Uniform rank bound, at the balanced choice of truncation orders. -/
theorem rank_bound (L : Wedge p N →ₗ[ℂ] Matrix ι κ ℂ)
    (hr : ∀ x ∈ cone p N, (L x).rank ≤ r) (hp : 0 < p) (w : Wedge p N) :
    (L w).rank ≤ r * bound p N := by
  obtain ⟨_,_,hU,hV,h⟩ := common (k := p/2) (b := (p-1)/2) L hr (by omega)
  rw [bound,mul_add]
  exact (rank_le_of_compresses (h w)).trans (Nat.add_le_add hV hU)

end TR31.Compression
