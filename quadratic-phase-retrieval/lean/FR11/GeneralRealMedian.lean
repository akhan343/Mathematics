module

public import FR11.GeneralRealCompression
public import FR11.GeneralTradeoff
public import FR11.GeneralInertia

/-!
# A median-balanced real symmetric kernel element

We apply the closed inertia condition to the complexification of the
real symmetric matrix. The resulting eigenvalue counts are those of
the original matrix.
-/

@[expose] public section
noncomputable section

open Matrix
open scoped Matrix.Norms.Elementwise

namespace FR11.RealStability.Lifted

open Stability.Median (inertiaSet count count_or diagonalReal inertia_closed inertia_iff)

variable {d m n : ℕ}

theorem complex_spectrum {X : Mat d} (h : X.IsHermitian) :
    (embed d X).charpoly = (diagonalReal h.eigenvalues).charpoly := by
  rw [embed,RingHom.mapMatrix_apply,charpoly_map,h.charpoly_eq,diagonalReal,
    charpoly_diagonal,Polynomial.map_prod]
  simp

theorem complex_frob {X : Mat d} (h : X.IsHermitian) :
    Stability.frob (embed d X) = ∑ i,h.eigenvalues i * h.eigenvalues i := by
  rw [embed_frob h,frob]
  conv_lhs => rw [spectral X h,rotate_trace]

theorem complex_pos {X : Mat d} (h : X.IsHermitian) :
    embed d X ∈ inertiaSet d n ↔ count h.eigenvalues ≤ n :=
  inertia_iff (complex_spectrum h) (complex_frob h)

theorem complex_neg {X : Mat d} (h : X.IsHermitian) :
    -embed d X ∈ inertiaSet d n ↔ count (-h.eigenvalues) ≤ n := by
  have he : (-embed d X).charpoly = (diagonalReal (-h.eigenvalues)).charpoly := by
    have h1 : (-X).charpoly = (diagonal (-h.eigenvalues)).charpoly := by
      conv_lhs => rw [spectral X h, rotate, ← map_neg, Unitary.conjStarAlgAut_apply,
        charpoly_mul_comm, ← mul_assoc, Unitary.coe_star_mul_self, one_mul]
      rw [diagonal_neg]
      rfl
    rw [← map_neg,embed,RingHom.mapMatrix_apply,charpoly_map,h1,diagonalReal,
      charpoly_diagonal,charpoly_diagonal,Polynomial.map_prod]
    simp
  apply inertia_iff he
  rw [← map_neg,embed_frob h.neg]
  have ht := complex_frob h
  rw [embed_frob h] at ht
  simpa [frob] using ht

abbrev Null (A : Family ℝ d m) := LinearMap.ker (Middle.kernelMap A)

theorem nullity (A : Family ℝ d m) : ambient d ≤ m + Module.finrank ℝ (Null A) := by
  have hr := (Middle.kernelMap A).range.finrank_le
  rw [Module.finrank_pi,Fintype.card_fin] at hr
  have hf := (Middle.kernelMap A).finrank_range_add_finrank_ker
  rw [dimension] at hf
  exact hf.ge.trans (Nat.add_le_add_right hr _)

def realize (A : Family ℝ d m) : Null A →ₗ[ℝ] Mat d :=
  (decode d).comp (Null A).subtype

theorem realize_ne {A : Family ℝ d m} {x : Null A} (hx : x ≠ 0) : realize A x ≠ 0 := by
  intro he
  exact hx (Subtype.ext (decode_injective (he.trans (map_zero (decode d)).symm)))

theorem balanced (A : Family ℝ d m) (hm : m+1 < ambient d) :
    ∃ X : Mat d, ∃ h : X.IsHermitian, X ≠ 0 ∧ linearMeasurement A X = 0 ∧
      count h.eigenvalues ≤ d/2 ∧ count (-h.eigenvalues) ≤ d/2 := by
  have hd : 1 < Module.finrank ℝ (Null A) := by have := nullity A; omega
  have hc := isConnected_compl_singleton_of_one_lt_rank
    (Module.one_lt_rank_of_one_lt_finrank hd) (0 : Null A)
  let S := inertiaSet d (d/2)
  let F : Null A → Pauli.Mat d := fun x => embed d (realize A x)
  have hf : Continuous F := by
    unfold F embed
    apply continuous_matrix
    intro i j
    exact Complex.continuous_ofReal.comp
      ((realize A).continuous_of_finiteDimensional.matrix_elem i j)
  let T := F ⁻¹' S
  let T' := (-F) ⁻¹' S
  have ht : IsClosed T := (inertia_closed _ _).preimage hf
  have ht' : IsClosed T' := (inertia_closed _ _).preimage hf.neg
  have he : ({0} : Set (Null A))ᶜ ⊆ T ∪ T' := by
    intro x _
    have h : (realize A x).IsHermitian := decode_hermitian _
    exact (count_or h.eigenvalues).imp (complex_pos h).mpr (complex_neg h).mpr
  have hn : (({0} : Set (Null A))ᶜ ∩ T).Nonempty := by
    obtain ⟨x,hx⟩ := hc.nonempty
    rcases he hx with h|h
    · exact ⟨x,hx,h⟩
    · exact ⟨-x,neg_ne_zero.mpr (show x ≠ 0 from hx),by
        change embed d (realize A (-x)) ∈ S
        rw [map_neg,map_neg]
        exact h⟩
  have hn' : (({0} : Set (Null A))ᶜ ∩ T').Nonempty := by
    obtain ⟨x,hx,h⟩ := hn
    refine ⟨-x,neg_ne_zero.mpr (show x ≠ 0 from hx),?_⟩
    change -embed d (realize A (-x)) ∈ S
    rwa [map_neg,map_neg,neg_neg]
  obtain ⟨x,hx,hu,hv⟩ := isPreconnected_closed_iff.mp hc.isPreconnected T T' ht ht' he hn hn'
  have h : (realize A x).IsHermitian := decode_hermitian _
  exact ⟨_,h,realize_ne hx,LinearMap.mem_ker.mp x.property,
    (complex_pos h).mp hu,(complex_neg h).mp hv⟩

theorem real_capture {g : Fin d → ℝ}
    (hg : ∀ U : unitaryGroup (Fin d) ℂ, Stability.rotate U g ∈ differenceCone ℂ d)
    (U : unitaryGroup (Fin d) ℝ) : rotate U g ∈ differenceCone ℝ d := by
  have he := hg 1
  rw [Stability.rotate,map_one] at he
  have ht := (diagonal_differenceCone_iff (𝕜 := ℂ) g).mp he
  exact differenceCone_unitary ((diagonal_differenceCone_iff (𝕜 := ℝ) g).mpr ht) U

theorem gain_of_capture {A : Family ℝ d m} {X : Mat d} {c : ℝ} (hx : X.IsHermitian)
    (he : Stability.Captures hx.eigenvalues n) (hn : X ≠ 0) (hk : linearMeasurement A X = 0)
    (hc : Contractive A) (hs : Stable A c) :
    c ≤ 1 - 1 / (n : ℝ) := by
  obtain ⟨g,hg,hi,hf⟩ := he
  let H := rotate hx.eigenvectorUnitary g
  have hcone := real_capture hg hx.eigenvectorUnitary
  have hh := differenceCone_hermitian hcone
  have h1 : frob H = ∑ i, g i * g i := by rw [frob, rotate_trace]
  have h2 : trace (X*H) = frob H := by
    conv_lhs => rw [spectral X hx,rotate_trace]
    exact hi.trans h1.symm
  have h3 := complex_frob hx
  rw [embed_frob hx] at h3
  rw [← h3, ← h1] at hf
  have hpos : 0 < (n : ℝ) * frob H := (frob_pos hx hn).trans_le hf
  have hnp := pos_of_mul_pos_left hpos (frob_nonneg hh)
  have h4 := hc (X - (n : ℝ) • H) (hx.sub (hh.smul (IsSelfAdjoint.all _)))
  rw [energy_sub hk, frob_sub, h2] at h4
  have h5 := mul_le_mul_of_nonneg_left (hs H hcone) (sq_nonneg (n : ℝ))
  apply (mul_le_mul_iff_left₀ (mul_pos hnp hpos)).mp
  field_simp
  nlinarith

end FR11.RealStability.Lifted
