module

public import FR11.GeneralRealPeriod
public import FR11.GeneralSharp
public import Mathlib.Data.Sym.Card

/-!
# Real symmetric Hilbert coordinates and the normalized lower gain
-/

@[expose] public section
noncomputable section

open Matrix
open scoped RealInnerProductSpace

namespace FR11.RealStability

variable {d m n : ℕ}

abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℝ
abbrev Space (d : ℕ) := EuclideanSpace ℝ (Sym2 (Fin d))

def ambient (d : ℕ) := d*(d+1)/2

def frob (H : Mat d) := trace (H*H)

def energy (A : Family ℝ d m) (H : Mat d) := ∑ j, trace (A j * H) ^ 2

def Contractive (A : Family ℝ d m) := ∀ H : Mat d, H.IsHermitian → energy A H ≤ frob H

def Stable (A : Family ℝ d m) (c : ℝ) :=
  ∀ H ∈ differenceCone ℝ d, c * frob H ≤ energy A H

structure Saturated (A : Family ℝ d m) : Prop where
  herm : ∀ j, (A j).IsHermitian
  contraction : Contractive A
  stable : Stable A (1-2/(d:ℝ))

theorem dimension : Module.finrank ℝ (Space d) = ambient d := by
  rw [finrank_euclideanSpace,Sym2.card, Fintype.card_fin, Nat.choose_two_right,ambient]
  simp [mul_comm]

def weight (i j : Fin d) : ℝ := if i = j then 1 else Real.sqrt 2

theorem weight_ne (i j : Fin d) : weight i j ≠ 0 := by
  unfold weight
  split <;> positivity

def decode (d : ℕ) : Space d →ₗ[ℝ] Mat d where
  toFun z := Matrix.of fun i j => z s(i,j) / weight i j
  map_add' z w := by ext i j; simp [add_div]
  map_smul' r z := by ext i j; simp [mul_div_assoc]

theorem decode_hermitian (z : Space d) : (decode d z).IsHermitian := by
  apply IsHermitian.ext
  intro i j
  simp [decode,weight,Sym2.eq_swap (a := j) (b := i),eq_comm]

def encode (H : Mat d) : Space d := WithLp.toLp 2
  (Sym2.lift ⟨fun i j => ((H i j + H j i)/2) * weight i j,
    fun i j => by simp [weight, add_comm,eq_comm]⟩)

theorem encode_apply {H : Mat d} (h : H.IsHermitian) (i j : Fin d) :
    encode H s(i,j) = H i j * weight i j := by
  have he : H j i = H i j := by simpa using h.apply i j
  simp [encode,he]

theorem decode_encode {H : Mat d} (h : H.IsHermitian) : decode d (encode H) = H := by
  ext i j
  change encode H s(i,j) / weight i j = H i j
  rw [encode_apply h,mul_div_cancel_right₀ _ (weight_ne _ _)]

theorem encode_decode (x : Space d) : encode (decode d x) = x := by
  ext p
  induction p using Sym2.inductionOn with
  | _ i j =>
    rw [encode_apply (decode_hermitian _)]
    exact div_mul_cancel₀ _ (weight_ne _ _)

theorem decode_injective : Function.Injective (decode d) :=
  Function.LeftInverse.injective (g := encode) encode_decode

theorem inner_encode {X Y : Mat d} (hx : X.IsHermitian) (hy : Y.IsHermitian) :
    ⟪encode X, encode Y⟫ = trace (X*Y) := by
  let f : Fin d × Fin d → ℝ := fun p => X p.1 p.2 * Y p.2 p.1
  have he : trace (X*Y) = ∑ p, f p := by
    rw [Fintype.sum_prod_type]
    rfl
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, he,
    ← Finset.sum_fiberwise Finset.univ (fun p => s(p.1,p.2)) f]
  apply Finset.sum_congr rfl
  intro p _
  induction p using Sym2.inductionOn with
  | _ i j =>
    have hm : Finset.univ.filter (fun z : Fin d × Fin d => s(z.1,z.2) = s(i,j)) =
        {(i,j),(j,i)} := by
      ext ⟨a,b⟩
      simp
    rw [hm, Pi.star_apply, star_trivial, encode_apply hx,encode_apply hy]
    have ha : X j i = X i j := by simpa using hx.apply i j
    have hb : Y j i = Y i j := by simpa using hy.apply i j
    by_cases hij : i = j
    · subst j
      simp [weight,f,mul_comm]
    · rw [Finset.sum_pair (by simp [hij])]
      simp [f,ha,hb,weight,hij]
      linear_combination X i j * Y i j * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)

theorem normSq_encode {H : Mat d} (hh : H.IsHermitian) : ‖encode H‖^2 = frob H := by
  rw [← real_inner_self_eq_norm_sq,inner_encode hh hh,frob]

theorem frob_pos {H : Mat d} (hh : H.IsHermitian) (hn : H ≠ 0) : 0 < frob H := by
  have he : encode H ≠ 0 := by
    intro hz
    apply hn
    rw [← decode_encode hh,hz,map_zero]
  rw [← normSq_encode hh]
  exact sq_pos_of_pos (norm_pos_iff.mpr he)

theorem energy_encode {A : Family ℝ d n} (ha : ∀ i, (A i).IsHermitian)
    {H : Mat d} (hh : H.IsHermitian) :
    energy A H = ∑ i, ⟪encode (A i), encode H⟫^2 := by
  apply Finset.sum_congr rfl
  intro i _
  rw [inner_encode (ha i) hh]

structure Ortho (A : Family ℝ d n) : Prop where
  herm : ∀ i, (A i).IsHermitian
  gram : ∀ i j, trace (A i * A j) = if i = j then 1 else 0

theorem ortho_iff {A : Family ℝ d n} (ha : ∀ i, (A i).IsHermitian) :
    Ortho A ↔ Orthonormal ℝ (fun i => encode (A i)) := by
  rw [orthonormal_iff_ite]
  simp only [inner_encode (ha _) (ha _)]
  exact ⟨Ortho.gram, fun h => ⟨ha,h⟩⟩

theorem Ortho.encode_orthonormal {A : Family ℝ d n} (h : Ortho A) :
    Orthonormal ℝ (fun i => encode (A i)) := (ortho_iff h.herm).mp h

theorem Ortho.bound {A : Family ℝ d n} (h : Ortho A) : n ≤ ambient d := by
  have hh := h.encode_orthonormal.linearIndependent.fintype_card_le_finrank
  simpa only [dimension,Fintype.card_fin] using hh

theorem orthonormal_complement {v : Fin n → Space d} (hv : Orthonormal ℝ v)
    (hm : m+n = ambient d) :
    ∃ w : Fin m → Space d, Orthonormal ℝ w ∧
      ∀ x, (∑ i, ⟪w i, x⟫^2) + ∑ j, ⟪v j, x⟫^2 = ‖x‖^2 := by
  let s := Set.range (Sum.inr : Fin n → Fin m ⊕ Fin n)
  let W : Fin m ⊕ Fin n → Space d := Sum.elim (fun _ => 0) v
  have hs : Orthonormal ℝ (s.domRestrict W) := by
    classical
    rw [orthonormal_iff_ite]
    rintro ⟨_,i,rfl⟩ ⟨_,j,rfl⟩
    simp [Set.domRestrict_apply, W, orthonormal_iff_ite.mp hv, Subtype.ext_iff]
  have hr : Module.finrank ℝ (Space d) = Fintype.card (Fin m ⊕ Fin n) := by
    simpa only [dimension,Fintype.card_sum,Fintype.card_fin] using hm.symm
  obtain ⟨b,hb⟩ := hs.exists_orthonormalBasis_extension_of_card_eq hr
  refine ⟨b ∘ Sum.inl, b.orthonormal.comp _ Sum.inl_injective, fun x => ?_⟩
  have he (j : Fin n) : b (Sum.inr j) = v j := hb _ ⟨j,rfl⟩
  have hi := b.sum_sq_inner_right x
  rw [Fintype.sum_sum_type] at hi
  simpa only [he, Function.comp_apply] using hi

theorem Ortho.complement {A : Family ℝ d n} (h : Ortho A) :
    ∃ B : Family ℝ d (ambient d-n), Ortho B ∧
      ∀ H : Mat d, H.IsHermitian → energy B H + energy A H = frob H := by
  obtain ⟨w,hw,he⟩ := orthonormal_complement h.encode_orthonormal (Nat.sub_add_cancel h.bound)
  refine ⟨fun i => decode d (w i), (ortho_iff (fun _ => decode_hermitian _)).mpr
    (by simpa only [encode_decode] using hw), fun H hh => ?_⟩
  rw [energy_encode (fun i => decode_hermitian (w i)) hh, energy_encode h.herm hh]
  simp only [encode_decode, he, normSq_encode hh]

end FR11.RealStability
