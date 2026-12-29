module

public import FR11.GeneralSOS

/-!
# Complementary Hermitian measurements via a real orthonormal basis

The real coordinates of a Hermitian matrix are Re(Xᵢⱼ)+Im(Xᵢⱼ), with
one coordinate for each ordered pair (i,j). The map is an isometry.
-/

@[expose] public section

noncomputable section

open Matrix Complex
open scoped ComplexConjugate RealInnerProductSpace

namespace FR11.Stability

open Pauli

variable {d m n : ℕ}

abbrev Coordinates (d : ℕ) := EuclideanSpace ℝ (Fin d × Fin d)

def encode (X : Mat d) : Coordinates d :=
  WithLp.toLp 2 (fun ij => (X ij.1 ij.2).re + (X ij.1 ij.2).im)

def decode (x : Coordinates d) : Mat d :=
  (1 / 2 : ℝ) • hermitize d (Matrix.of fun i j => x (i,j))

theorem decode_hermitian (x : Coordinates d) : (decode x).IsHermitian :=
  (hermitize_hermitian _).smul (IsSelfAdjoint.all _)

theorem encode_decode (x : Coordinates d) : encode (decode x) = x := by
  ext ⟨i,j⟩
  simp [encode,decode,hermitize,Complex.real_smul]
  ring

theorem decode_encode {X : Mat d} (h : X.IsHermitian) : decode (encode X) = X := by
  ext i j
  apply Complex.ext <;> simp [decode,encode,hermitize,star_entry h i j,Complex.real_smul] <;> ring

theorem inner_encode {X Y : Mat d} (hx : X.IsHermitian) (hy : Y.IsHermitian) :
    ⟪encode X, encode Y⟫ = (trace (X*Y)).re := by
  let f := fun i j =>
    ((Y i j).re + (Y i j).im) * ((X i j).re + (X i j).im)
  have he (i j : Fin d) : f i j + f j i = 2 * (X i j * Y j i).re := by
    unfold f
    rw [star_entry hx i j, star_entry hy i j]
    simp only [mul_re, conj_re, conj_im]
    ring
  have hs : (∑ i, ∑ j, (f i j + f j i)) = ∑ i, ∑ j, 2 * (X i j * Y j i).re := by
    simp only [he]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hs
  rw [Finset.sum_comm (f := fun i j => f j i)] at hs
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_prod_type]
  simp only [encode, Pi.star_apply, star_trivial, WithLp.ofLp_toLp, trace, diag_apply,
    Matrix.mul_apply, re_sum]
  change ∑ i, ∑ j, f i j = _
  linarith

theorem normSq_encode {H : Mat d} (hh : H.IsHermitian) : ‖encode H‖^2 = frob H := by
  rw [← real_inner_self_eq_norm_sq, inner_encode hh hh, frob_trace hh]

theorem energy_encode {A : Family ℂ d n} (ha : ∀ i, (A i).IsHermitian)
    {H : Mat d} (hh : H.IsHermitian) :
    energy A H = ∑ i, ⟪encode (A i), encode H⟫^2 := by
  apply Finset.sum_congr rfl
  intro i _
  rw [inner_encode (ha i) hh, trace_normSq (ha i) hh]

/-- Hermitian rows with orthonormal trace pairings. -/
structure Ortho (A : Family ℂ d n) : Prop where
  herm : ∀ i, (A i).IsHermitian
  gram : ∀ i j, trace (A i * A j) = if i = j then 1 else 0

theorem Ortho.encode_orthonormal {A : Family ℂ d n} (h : Ortho A) :
    Orthonormal ℝ (fun i => encode (A i)) := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [inner_encode (h.herm _) (h.herm _), h.gram]
  split <;> simp

theorem Ortho.bound {A : Family ℂ d n} (h : Ortho A) : n ≤ d * d := by
  have hh := h.encode_orthonormal.linearIndependent.fintype_card_le_finrank
  simpa [Coordinates, finrank_euclideanSpace] using hh

theorem ortho_iff {A : Family ℂ d n} (ha : ∀ i, (A i).IsHermitian) :
    Ortho A ↔ Orthonormal ℝ (fun i => encode (A i)) := by
  refine ⟨Ortho.encode_orthonormal, fun h => ⟨ha, fun i j => ?_⟩⟩
  rw [← trace_mul_cast (ha i) (ha j), ← inner_encode (ha i) (ha j)]
  have he := orthonormal_iff_ite.mp h i j
  rw [he]
  split <;> simp

theorem orthonormal_complement {v : Fin n → Coordinates d} (hv : Orthonormal ℝ v)
    (hm : m+n = d*d) :
    ∃ w : Fin m → Coordinates d, Orthonormal ℝ w ∧
      ∀ x, (∑ i, ⟪w i, x⟫^2) + ∑ j, ⟪v j, x⟫^2 = ‖x‖^2 := by
  let s := Set.range (Sum.inr : Fin n → Fin m ⊕ Fin n)
  let W : Fin m ⊕ Fin n → Coordinates d := Sum.elim (fun _ => 0) v
  have hs : Orthonormal ℝ (s.domRestrict W) := by
    classical
    rw [orthonormal_iff_ite]
    rintro ⟨_,i,rfl⟩ ⟨_,j,rfl⟩
    simp [Set.domRestrict_apply, W, orthonormal_iff_ite.mp hv, Subtype.ext_iff]
  have hr : Module.finrank ℝ (Coordinates d) = Fintype.card (Fin m ⊕ Fin n) := by
    simpa [Coordinates, finrank_euclideanSpace] using hm.symm
  obtain ⟨b,hb⟩ := hs.exists_orthonormalBasis_extension_of_card_eq hr
  refine ⟨b ∘ Sum.inl, b.orthonormal.comp _ Sum.inl_injective, fun x => ?_⟩
  have he (j : Fin n) : b (Sum.inr j) = v j := hb _ ⟨j,rfl⟩
  have hi := b.sum_sq_inner_right x
  rw [Fintype.sum_sum_type] at hi
  simpa only [he, Function.comp_apply] using hi

theorem Ortho.complement {A : Family ℂ d n} (h : Ortho A) :
    ∃ B : Family ℂ d (d*d-n), Ortho B ∧
      ∀ H : Mat d, H.IsHermitian → energy B H + energy A H = frob H := by
  obtain ⟨w,hw,he⟩ := orthonormal_complement h.encode_orthonormal (Nat.sub_add_cancel h.bound)
  refine ⟨fun i => decode (w i), (ortho_iff (fun _ => decode_hermitian _)).mpr
    (by simpa only [encode_decode] using hw), fun H hh => ?_⟩
  rw [energy_encode (fun i => decode_hermitian (w i)) hh, energy_encode h.herm hh]
  simp only [encode_decode, he, normSq_encode hh]

end FR11.Stability
