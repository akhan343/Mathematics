module

public import MF31.Deletion
import all MF31.Deletion
import all MF31.Spectral
import TauCeti.LinearAlgebra.Basis.SumExtend
import Mathlib.LinearAlgebra.Matrix.Basis

/-!
# Real invariant plane and the number of exceptional roots

For an unstable P² matrix of order m+2 isolate one nonreal conjugate pair
in real upper block triangular form. A second bad pair, counted on the
quotient, would give at least four roots in the closed right half-plane
of det(zI+A), even when the two pairs coincide.
-/

@[expose] public section
namespace MF31.Cube
open Matrix Polynomial Spectral Deletion ComplexConjugate
noncomputable section
namespace Block
variable {m : ℕ}
local notation "E" => Fin (m+2) → ℝ
local notation "J" => Fin 2 ⊕ Fin m
local notation "M" => Matrix (Fin (m+2)) (Fin (m+2)) ℝ
local notation "L" => Matrix (Fin (m+2)) (Fin 2 ⊕ Fin m) ℝ
local notation "R" => Matrix (Fin 2 ⊕ Fin m) (Fin (m+2)) ℝ
local notation "C₃" => Matrix (Fin m) (Fin m) ℝ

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
  have hcard : Fintype.card K = m := by
    have hc : Module.finrank ℝ E = Fintype.card (Fin 2 ⊕ K) :=
      Module.finrank_eq_card_basis (ι := Fin 2 ⊕ K) w
    simp at hc
    omega
  let e : (Fin 2 ⊕ K) ≃ J := Equiv.sumCongr (Equiv.refl _) (Fintype.equivFinOfCardEq hcard)
  refine ⟨w.reindex e, ?_, ?_⟩
  · rw [Module.Basis.reindex_apply]; exact Module.Basis.sumExtend_apply_inl hli 0
  · rw [Module.Basis.reindex_apply]; exact Module.Basis.sumExtend_apply_inl hli 1

private theorem blocks (A : M) (x y : ℝ) (hy : y ≠ 0)
    (hz : aeval ((x : ℂ) + Complex.I*y) (-A).charpoly = 0) :
    ∃ (S : L) (T : R) (U : Matrix (Fin 2) (Fin m) ℝ) (B : C₃),
      S*T = 1 ∧ T*S = 1 ∧ T*A*S = fromBlocks !![-x,-y;y,-x] U 0 B := by
  obtain ⟨a,b,hli,ha,hb⟩ := plane A x y hy hz
  obtain ⟨v,hv,hv'⟩ := extend_plane a b hli
  rw [← hv, ← hv'] at ha hb
  let w := Pi.basisFun ℝ (Fin (m+2))
  let N := LinearMap.toMatrix v v (Matrix.toLin' A)
  have hN : v.toMatrix w * A * w.toMatrix v = N := by
    have hh := basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix v w v w
      (Matrix.toLin' A)
    rw [show w = Pi.basisFun ℝ (Fin (m+2)) from rfl, LinearMap.toMatrix_eq_toMatrix',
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

private theorem char_block (A : M) (x y : ℝ) (S : L) (T : R) (U : Matrix (Fin 2) (Fin m) ℝ)
    (B : C₃) (hST : S*T = 1)
    (hblk : T*A*S = fromBlocks !![-x,-y;y,-x] U 0 B) :
    (-A).charpoly = (-!![-x,-y;y,-x]).charpoly * (-B).charpoly := by
  have ht := Matrix.charpoly_mul_comm_of_le (-(T*A)) S (by simp [Nat.add_comm])
  rw [Matrix.neg_mul, hblk, Matrix.fromBlocks_neg, neg_zero,
    Matrix.charpoly_fromBlocks_zero₂₁, Matrix.mul_neg, ← Matrix.mul_assoc, hST,
    Matrix.one_mul] at ht
  simpa [Nat.add_comm] using ht.symm

private theorem off_cut {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (h : IsP2 A) (z : ℂ) (hx : 0 ≤ z.re) (hz : aeval z (-A).charpoly = 0) :
    0 < z.re ∧ z.im ≠ 0 := by
  rw [eval_shift] at hz
  have hy : z.im ≠ 0 := by
    intro hy
    obtain hx | hx := hx.eq_or_lt
    · have hz' : z = 0 := Complex.ext hx.symm hy
      rw [hz'] at hz
      have hp := shift_zero h.1
      rw [hz, Complex.zero_re] at hp
      exact (lt_irrefl _) hp
    have hz' : shift A z = Complex.ofRealHom.mapMatrix (z.re • 1 + A) := by
      rw [shift,map_add]
      congr 1
      ext i j
      by_cases hij : i = j
      · simp [hij,RingHom.mapMatrix_apply]
        exact Complex.ext rfl hy
      · simp [hij,RingHom.mapMatrix_apply]
    rw [hz', ← RingHom.map_det] at hz
    exact (shift_pos h.1 _ hx).ne' ((map_eq_zero_iff Complex.ofRealHom
      Complex.ofReal_injective).mp hz)
  refine ⟨lt_of_le_of_ne hx ?_,hy⟩
  intro he
  have hz' : z = Complex.I * z.im := by
    apply Complex.ext <;> simp [←he]
  conv at hz => lhs; arg 1; arg 2; rw [hz']
  have hm := congrArg Matrix.det (shifted_mul A z.im)
  rw [Matrix.det_mul, hz, mul_zero, ← RingHom.map_det] at hm
  exact (shift_pos h.2 _ (sq_pos_of_ne_zero hy)).ne' ((map_eq_zero_iff Complex.ofRealHom
    Complex.ofReal_injective).mp hm.symm)

private theorem conj_root {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (z : ℂ)
    (hz : aeval z (-A).charpoly = 0) : aeval (conj z) (-A).charpoly = 0 := by
  rw [eval_shift] at hz ⊢
  have h := congrArg (conj : ℂ → ℂ) hz
  rw [RingHom.map_det, map_zero] at h
  convert h using 2
  ext i j
  simp [shift, RingHom.mapMatrix_apply, Matrix.one_apply, apply_ite]

private theorem two_roots (A : M) (B : C₃) (h : IsP2 A)
    (lift : ∀ z : ℂ, aeval z (-B).charpoly = 0 → aeval z (-A).charpoly = 0)
    (v : Fin m → ℂ) (hv : ∀ z : ℂ, aeval z (-B).charpoly = ∏ i, (z - v i))
    (hb : ¬ Stable B) :
    1 < (Finset.univ.filter (fun i => 0 ≤ (v i).re)).card := by
  obtain ⟨z,hx,hz⟩ := bad_root hb
  rw [← eval_shift] at hz
  have hy := (off_cut A h z hx (lift z hz)).2
  have hc := conj_root B z hz
  rw [hv, Finset.prod_eq_zero_iff] at hz hc
  obtain ⟨i,hi,hvi⟩ := hz
  obtain ⟨j,hj,hvj⟩ := hc
  have ei := (sub_eq_zero.mp hvi).symm
  have ej := (sub_eq_zero.mp hvj).symm
  refine Finset.one_lt_card.mpr ⟨i, Finset.mem_filter.mpr ⟨hi,by simpa [ei]⟩,
    j, Finset.mem_filter.mpr ⟨hj,by simpa [ej]⟩, ?_⟩
  intro he
  rw [he,ej] at ei
  exact hy (Complex.conj_eq_iff_im.mp ei)

private theorem quotient (A : M) (x y : ℝ) (hx : 0 < x) (B : C₃) (h : IsP2 A)
    (hc : (-A).charpoly = (-!![-x,-y;y,-x]).charpoly * (-B).charpoly)
    (v : Fin m → ℂ) (hv : ∀ z : ℂ, aeval z (-B).charpoly = ∏ i, (z - v i))
    (count : ∀ u : J → ℂ, (∀ z : ℂ, aeval z (-A).charpoly = ∏ i, (z - u i)) →
      (Finset.univ.filter (fun i => 0 ≤ (u i).re)).card < 4) : Stable B := by
  let u : J → ℂ := Sum.elim ![(x:ℂ)+Complex.I*y, (x:ℂ)-Complex.I*y] v
  have hu (z : ℂ) : aeval z (-A).charpoly = ∏ i, (z - u i) := by
    rw [hc, map_mul, hv, Fintype.prod_sum_type, Fin.prod_univ_two]
    congr 1
    rw [eval_shift]
    simp [shift, det_fin_two, RingHom.mapMatrix_apply, u]
    linear_combination (y:ℂ)^2 * Complex.I_sq
  have hcount := count u hu
  rw [Finset.card_filter, Fintype.sum_sum_type, Fin.sum_univ_two] at hcount
  simp only [u, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero,
    Matrix.cons_val_one, Complex.add_re, Complex.sub_re, Complex.ofReal_re,
    Complex.mul_re, Complex.ofReal_im, Complex.I_re, zero_mul, mul_zero, sub_zero, add_zero,
    ite_eq_left hx.le] at hcount
  by_contra hb
  have ht := two_roots A B h (fun z hz => by rw [hc,map_mul,hz,mul_zero]) v hv hb
  rw [Finset.card_filter] at ht
  exact (Nat.not_lt_of_ge (Nat.add_le_add_left ht 2)) hcount

end Block

open Block

/-- Isolating a single unstable pair from a P² matrix also works with
a nondiagonalizable stable quotient. Root counts include multiplicities. -/
theorem block_form {m : ℕ} (A : Matrix (Fin (m+2)) (Fin (m+2)) ℝ)
    (h : IsP2 A) (hs : ¬ Stable A)
    (split : ∀ B : Matrix (Fin m) (Fin m) ℝ, ∃ v : Fin m → ℂ,
      ∀ z : ℂ, aeval z (-B).charpoly = ∏ i, (z - v i))
    (count : ∀ u : Fin 2 ⊕ Fin m → ℂ, (∀ z : ℂ, aeval z (-A).charpoly = ∏ i, (z - u i)) →
      (Finset.univ.filter (fun i => 0 ≤ (u i).re)).card < 4) :
    ∃ (x y : ℝ) (S : Matrix (Fin (m+2)) (Fin 2 ⊕ Fin m) ℝ)
      (T : Matrix (Fin 2 ⊕ Fin m) (Fin (m+2)) ℝ)
      (U : Matrix (Fin 2) (Fin m) ℝ) (B : Matrix (Fin m) (Fin m) ℝ),
      0 < x ∧ y ≠ 0 ∧ S*T = 1 ∧ T*S = 1 ∧
      T*A*S = fromBlocks !![-x,-y;y,-x] U 0 B ∧ Stable B := by
  obtain ⟨z,hx,hz⟩ := bad_root hs
  rw [← eval_shift] at hz
  obtain ⟨hx',hy⟩ := off_cut A h z hx hz
  have hz' : aeval ((z.re:ℂ)+Complex.I*z.im) (-A).charpoly = 0 := by
    rw [mul_comm Complex.I, Complex.re_add_im, hz]
  obtain ⟨S,T,U,B,hst,hts,hblk⟩ := blocks A z.re z.im hy hz'
  obtain ⟨v,hv⟩ := split B
  exact ⟨z.re,z.im,S,T,U,B,hx',hy,hst,hts,hblk,Block.quotient A z.re z.im hx' B h
    (char_block A z.re z.im S T U B hst hblk) v hv count⟩

end
end MF31.Cube
