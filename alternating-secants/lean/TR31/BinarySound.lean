module
public import TR31.BinaryEval
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! A binary left inverse yields complex independence. The dual matrix is
defined over the integers, then evaluated in characteristic two and zero. -/

@[expose] public section
noncomputable section
namespace TR31.Binary
open exteriorPower Module
variable {p n : ℕ}

abbrev Index (p n : ℕ) := Set.powersetCard (Fin n) p
def order (I : Index p n) : Fin p → Fin n := Set.powersetCard.ofFinEmbEquiv.symm I

lemma reorder {f : Fin p → Fin n} (h : Function.Injective f) :
    ∃ I : Index p n, ∃ σ : Equiv.Perm (Fin p), f = order I ∘ σ := by
  let I : Index p n :=
    ⟨Finset.univ.image f,by simp [Finset.card_image_of_injective _ h]⟩
  have hf (i) : ∃ j, order I j = f i := by
    apply (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem I _).mpr
    change f i ∈ Finset.univ.image f
    exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
  choose g hg using hf
  have hg' : Function.Injective g := by
    intro i j hij
    exact h (by rw [← hg,← hg,hij])
  exact ⟨I,Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg'),funext (fun i => (hg i).symm)⟩

lemma encode_perm (f : Fin p → Fin n) (σ : Equiv.Perm (Fin p)) :
    encode (f ∘ σ) = encode f := by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  rw [encode_bit,encode_bit]
  symm
  exact σ.surjective.exists

def weight (u : ℕ → ℕ) (i : ℕ) (I : Index p n) : ℕ :=
  if (u (encode (order I))).testBit i then 1 else 0

variable (R : Type) [CommRing R]
def dual (p n : ℕ) (u : ℕ → ℕ) (i : ℕ) :
    Module.Dual R (⋀[R]^p (Fin n → R)) :=
  ∑ I : Index p n, (weight u i I : R) • ιMultiDual R p (Pi.basisFun R (Fin n)) I

lemma dual_order (u : ℕ → ℕ) (i : ℕ) (I : Index p n) :
    dual R p n u i (ιMulti R p (Pi.basisFun R (Fin n) ∘ order I)) = (weight u i I : R) := by
  unfold dual
  rw [LinearMap.sum_apply,Finset.sum_eq_single_of_mem I (Finset.mem_univ I)]
  · rw [LinearMap.smul_apply,smul_eq_mul]
    change _ * ιMultiDual _ _ _ _ (ιMulti_family R p (Pi.basisFun R (Fin n)) I) = _
    rw [ιMultiDual_apply_diag,mul_one]
  · intro J _ h
    rw [LinearMap.smul_apply,smul_eq_mul]
    change _ * ιMultiDual _ _ _ _ (ιMulti_family R p (Pi.basisFun R (Fin n)) I) = _
    rw [ιMultiDual_apply_nondiag _ _ _ _ _ h,mul_zero]

lemma dual_reads (u : ℕ → ℕ) (i : ℕ) :
    Reads ((dual K p n u i).compAlternatingMap (ιMulti K p)) u i 0 := by
  intro f
  by_cases h : Function.Injective f
  · have hc : clean f 0 := ⟨h,fun _ => by simp⟩
    rw [ite_eq_left hc,Nat.zero_or]
    obtain ⟨I,σ,rfl⟩ := reorder h
    rw [encode_perm,← Function.comp_assoc,AlternatingMap.map_perm]
    have he : ((dual K p n u i).compAlternatingMap (ιMulti K p)) (basis ∘ order I) =
        readBit (u (encode (order I))) i := by
      change dual _ _ _ _ _ (ιMulti K _ (Pi.basisFun K (Fin n) ∘ order I)) = _
      rw [dual_order]
      simp [weight,readBit]
    rw [he]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e|e
    · rw [e,one_smul]
    · rw [e]
      change (-1:ℤ) • readBit _ _ = _
      rw [neg_smul,one_smul]
      exact (show ∀ a : K, -a = a by decide) _
  · rw [AlternatingMap.map_eq_zero_of_not_injective,ite_eq_right]
    · exact fun hc => h hc.1
    · exact fun h' => h h'.of_comp

variable [NeZero n]

def wide (g : ℕ) (j : Fin n) : Fin n → ℤ :=
  fun k => ((transform g j k).val : ℤ)

def pairing (p n : ℕ) [NeZero n] (xs : List (ℕ × ℕ)) (u g : ℕ → ℕ) :
    Matrix (Fin xs.length) (Fin xs.length) ℤ :=
  Matrix.of fun i j => dual ℤ p n u i (ιMulti ℤ p
    (wide (g xs[j.val].1) ∘ slot p n xs[j.val].2))

omit [NeZero n] in
lemma map_dual (u : ℕ → ℕ) (i : ℕ) (f : Fin p → Fin n → ℤ) :
    Int.castRingHom R (dual ℤ p n u i (ιMulti ℤ p f)) =
    dual R p n u i (ιMulti R p (fun j k => (f j k : R))) := by
  simp only [dual,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,
    ιMultiDual_apply_ιMulti,Basis.coord_apply,Pi.basisFun_repr,map_sum,map_mul,
    map_natCast,RingHom.map_det]
  apply Finset.sum_congr rfl
  intro I _
  congr 2

theorem sound (p n : ℕ) [NeZero n] (G : List (List ℕ)) (u g : ℕ → ℕ)
    (h : run u g p n 0 (columns G) = true) : Independent p n G := by
  let xs := columns G
  let M := pairing p n xs u g
  have he : (Int.castRingHom K).mapMatrix M = 1 := by
    ext i j
    let v := slot p n xs[j.val].2
    let a := g xs[j.val].1
    change Int.castRingHom K (dual ℤ p n u i (ιMulti ℤ p (wide a ∘ v))) = _
    rw [map_dual]
    have hw : (fun b k => ((wide a ∘ v) b k : K)) = transform a ∘ v := by
      funext b k; simp [wide]
    rw [hw]
    change ((dual K p n u i).compAlternatingMap (ιMulti K p))
      (transform a ∘ slot p n xs[j.val].2) = _
    rw [← (dual_reads _ _).eval,show go u a n p xs[j.val].2 0 = 1 <<< j.val by
      simpa using run_spec h j]
    simp [readBit,Nat.shiftLeft_eq,Matrix.one_apply]
    by_cases hij : i = j
    · subst j; simp
    · simp [Nat.testBit_two_pow,hij]
      exact fun h => hij (Fin.ext h.symm)
  have hm : M.det ≠ 0 := by
    intro hz
    have hh := (Int.castRingHom K).map_det M
    rw [he,Matrix.det_one,hz,map_zero] at hh
    exact zero_ne_one hh
  have hc : ((Int.castRingHom ℂ).mapMatrix M).det ≠ 0 := by
    rw [← RingHom.map_det]
    change (M.det : ℂ) ≠ 0
    exact_mod_cast hm
  refine ⟨fun i j k => (wide (g i) j k : ℂ),?_⟩
  let L := LinearMap.pi (fun i : Fin xs.length => dual ℂ p n u i)
  apply LinearIndependent.of_comp L
  convert Matrix.linearIndependent_cols_of_det_ne_zero hc using 1
  funext j i
  exact (map_dual ℂ u i (wide (g xs[j.val].1) ∘ slot p n xs[j.val].2)).symm

#print axioms sound
end TR31.Binary
