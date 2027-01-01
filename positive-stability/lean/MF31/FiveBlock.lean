module

public import MF31.FivePairs
import TauCeti.LinearAlgebra.Basis.SumExtend
import Mathlib.LinearAlgebra.Matrix.Basis

/-!
# Real block form of a putative order-five counterexample

Choose the real and imaginary parts of one complex eigenvector as the
first two basis vectors. The polynomial identity from the two coefficient
tests identifies the characteristic polynomial on the quotient, including
algebraic multiplicities.
-/
@[expose] public section
namespace MF31.Five
open Matrix Polynomial Spectral
noncomputable section
private abbrev E := Fin 5 → ℝ
private abbrev J := Fin 2 ⊕ Fin 3
private abbrev L := Matrix (Fin 5) J ℝ
private abbrev R := Matrix J (Fin 5) ℝ
private abbrev C₃ := Matrix (Fin 3) (Fin 3) ℝ

private theorem eval_shift {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (z : ℂ) :
    aeval z (-A).charpoly = (shift A z).det := by
  rw [← eval_map_algebraMap, ← Matrix.charpoly_map, Matrix.eval_charpoly,
    Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal]
  change (z • 1 - Complex.ofRealHom.mapMatrix (-A)).det = _
  rw [map_neg, sub_neg_eq_add]
  rfl

private theorem plane (A : M) (x y : ℝ) (hy : y ≠ 0)
    (hz : aeval ((x : ℂ) + Complex.I*y) (-A).charpoly = 0) :
    ∃ a b : E, LinearIndependent ℝ ![a,b] ∧
      A *ᵥ a = (-x) • a + y • b ∧ A *ᵥ b = (-y) • a + (-x) • b := by
  rw [eval_shift, ← Matrix.exists_mulVec_eq_zero_iff] at hz
  obtain ⟨v,hv,he⟩ := hz
  rw [shift, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at he
  let a : E := fun i => (v i).re
  let b : E := fun i => (v i).im
  have ha : A *ᵥ a = (-x) • a + y • b := by
    funext i
    have h := congrArg Complex.re (congrFun he i)
    simp [Matrix.mulVec, dotProduct, Complex.re_sum, Complex.mul_re,
      Complex.mul_im, RingHom.mapMatrix_apply] at h
    simp only [Matrix.mulVec, dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul, a, b]
    linarith only [h]
  have hb : A *ᵥ b = (-y) • a + (-x) • b := by
    funext i
    have h := congrArg Complex.im (congrFun he i)
    simp [Matrix.mulVec, dotProduct, Complex.im_sum, Complex.mul_re,
      Complex.mul_im, RingHom.mapMatrix_apply] at h
    simp only [Matrix.mulVec, dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul, a, b]
    linarith only [h]
  have hb₀ : b ≠ 0 := by
    intro h
    have hu : a = 0 := by
      rw [h, Matrix.mulVec_zero, smul_zero, add_zero] at hb
      exact (smul_eq_zero.mp hb.symm).resolve_left (neg_ne_zero.mpr hy)
    apply hv
    funext i
    exact Complex.ext (congrFun hu i) (congrFun h i)
  refine ⟨a,b,linearIndependent_fin2.mpr ⟨hb₀,?_⟩,ha,hb⟩
  change ∀ t : ℝ, t • b ≠ a
  intro t ht
  rw [← ht, Matrix.mulVec_smul, hb, ← ht] at ha
  have hn : y*(1+t^2) ≠ 0 := mul_ne_zero hy (by positivity)
  apply hb₀
  apply (smul_eq_zero.mp (show (y*(1+t^2)) • b = 0 from ?_)).resolve_left hn
  funext i
  have h := congrFun ha i
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, Pi.zero_apply] at h ⊢
  linarith only [h]

private theorem extend_plane (a b : E) (hli : LinearIndependent ℝ ![a,b]) :
    ∃ v : Module.Basis J ℝ E, v (.inl 0) = a ∧ v (.inl 1) = b := by
  classical
  let K := ↥(Module.Basis.sumExtendIndex hli)
  let w := Module.Basis.sumExtend hli
  have : Finite K := by
    let : Fintype (Fin 2 ⊕ K) := FiniteDimensional.fintypeBasisIndex w
    exact Finite.of_injective (Sum.inr : K → Fin 2 ⊕ K) Sum.inr_injective
  let := Fintype.ofFinite K
  have hcard : Fintype.card K = 3 := by
    have hc : Module.finrank ℝ E = Fintype.card (Fin 2 ⊕ K) :=
      Module.finrank_eq_card_basis (ι := Fin 2 ⊕ K) w
    simp [E] at hc
    omega
  let e : (Fin 2 ⊕ K) ≃ J := Equiv.sumCongr (Equiv.refl _) (Fintype.equivFinOfCardEq hcard)
  refine ⟨w.reindex e, ?_, ?_⟩
  · rw [Module.Basis.reindex_apply]; exact Module.Basis.sumExtend_apply_inl hli 0
  · rw [Module.Basis.reindex_apply]; exact Module.Basis.sumExtend_apply_inl hli 1

private theorem blocks (A : M) (x y : ℝ) (hy : y ≠ 0)
    (hz : aeval ((x : ℂ) + Complex.I*y) (-A).charpoly = 0) :
    ∃ (S : L) (T : R) (U : Matrix (Fin 2) (Fin 3) ℝ) (B : C₃),
      S*T = 1 ∧ T*S = 1 ∧ T*A*S = fromBlocks !![-x,-y;y,-x] U 0 B := by
  obtain ⟨a,b,hli,ha,hb⟩ := plane A x y hy hz
  obtain ⟨v,hv,hv'⟩ := extend_plane a b hli
  rw [← hv, ← hv'] at ha hb
  let w := Pi.basisFun ℝ (Fin 5)
  let N := LinearMap.toMatrix v v (Matrix.toLin' A)
  have hN : v.toMatrix w * A * w.toMatrix v = N := by
    have hh := basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix v w v w
      (Matrix.toLin' A)
    rw [show w = Pi.basisFun ℝ (Fin 5) from rfl, LinearMap.toMatrix_eq_toMatrix',
      LinearMap.toMatrix'_toLin'] at hh
    exact hh
  refine ⟨w.toMatrix v,v.toMatrix w,N.submatrix Sum.inl Sum.inr,N.submatrix Sum.inr Sum.inr,
    w.toMatrix_mul_toMatrix_flip v, v.toMatrix_mul_toMatrix_flip w, ?_⟩
  rw [hN]
  ext i j
  rcases j with j | j
  · unfold N
    rw [LinearMap.toMatrix_apply, Matrix.toLin'_apply]
    rcases i with i | i
    · fin_cases j <;> fin_cases i <;> simp [ha,hb]
    · fin_cases j <;> simp [ha,hb]
  · rcases i with i | i <;> rfl

private theorem char_block (A : M) (x y : ℝ) (S : L) (T : R) (U : Matrix (Fin 2) (Fin 3) ℝ)
    (B : C₃) (hST : S*T = 1)
    (hblk : T*A*S = fromBlocks !![-x,-y;y,-x] U 0 B) :
    (-A).charpoly = (-!![-x,-y;y,-x]).charpoly * (-B).charpoly := by
  have ht := Matrix.charpoly_mul_comm_of_le (-(T*A)) S (by simp [J])
  rw [Matrix.neg_mul, hblk, Matrix.fromBlocks_neg, neg_zero,
    Matrix.charpoly_fromBlocks_zero₂₁, Matrix.mul_neg, ← Matrix.mul_assoc, hST,
    Matrix.one_mul] at ht
  simpa [J] using ht.symm

private theorem quotient (A : M) (x y p q s : ℝ) (B : C₃)
    (hc : (-A).charpoly = (-!![-x,-y;y,-x]).charpoly * (-B).charpoly)
    (hf : ∀ z : ℂ, aeval z (-A).charpoly =
      (z-(x+Complex.I*y)) * (z-(x-Complex.I*y)) * (z^3+p*z^2+q*z+s))
    (hh : ∀ z : ℂ, 0 ≤ z.re → z^3 + p*z^2 + q*z + s ≠ 0) : Stable B := by
  let V : Matrix (Fin 2) (Fin 2) ℝ := !![-x,-y;y,-x]
  let f := algebraMap ℝ ℂ
  have he : Polynomial.map f (-B).charpoly =
      X^3 + C (p:ℂ) * X^2 + C (q:ℂ) * X + C (s:ℂ) := by
    apply mul_left_cancel₀ (((-V).charpoly_monic.map f).ne_zero)
    rw [← Polynomial.map_mul]
    change Polynomial.map f ((-!![-x,-y;y,-x]).charpoly * (-B).charpoly) = _
    rw [← hc]
    apply Polynomial.funext
    intro z
    unfold f
    rw [eval_map_algebraMap, hf, eval_mul, eval_map_algebraMap, eval_shift]
    have hv : (shift V z).det = (z-(x+Complex.I*y)) * (z-(x-Complex.I*y)) := by
      simp [V, shift, det_fin_two, RingHom.mapMatrix_apply]
      linear_combination (y:ℂ)^2 * Complex.I_sq
    rw [hv]
    simp
  by_contra bad
  obtain ⟨z,hx,hz⟩ := bad_root bad
  rw [← eval_shift, ← eval_map_algebraMap, he] at hz
  exact hh z hx (by simpa using hz)

/-- Real 2+3 block form. The quotient is positively stable without
a diagonalizability assumption on the original matrix or on the quotient. -/
theorem block_form (A : M) (h : IsP2 A) (hs : ¬ Stable A) :
    ∃ (x y : ℝ) (S : Matrix (Fin 5) (Fin 2 ⊕ Fin 3) ℝ)
      (T : Matrix (Fin 2 ⊕ Fin 3) (Fin 5) ℝ)
      (U : Matrix (Fin 2) (Fin 3) ℝ) (B : Matrix (Fin 3) (Fin 3) ℝ),
      0 < x ∧ y ≠ 0 ∧ S*T = 1 ∧ T*S = 1 ∧
      T*A*S = fromBlocks !![-x,-y;y,-x] U 0 B ∧ Stable B := by
  obtain ⟨x,y,p,q,s,hx,hy,_,_,_,_,hh,hf⟩ := single_pair A h hs
  have hz : aeval ((x:ℂ)+Complex.I*y) (-A).charpoly = 0 := by
    rw [hf, sub_self, zero_mul, zero_mul]
  obtain ⟨S,T,U,B,hst,hts,hblk⟩ := blocks A x y hy hz
  exact ⟨x,y,S,T,U,B,hx,hy,hst,hts,hblk,quotient A x y p q s B
    (char_block A x y S T U B hst hblk) hf hh⟩

end
end MF31.Five
