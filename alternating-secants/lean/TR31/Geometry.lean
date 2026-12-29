module

public import Mathlib.Algebra.CharZero.Infinite
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Algebra.MvPolynomial.Monad
public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import TauCeti.RingTheory.KrullDimension.FiniteType
public import TauCeti.RingTheory.MvPolynomial.ZariskiClosure

/-!
# From sums of exterior products to a finitely generated coordinate ring

The cone is defined using Mathlib's exterior power. Its sums are then expressed
in the exterior basis and closed by taking the zero locus of all vanishing
polynomials. Dimension throughout means Krull dimension of that affine
coordinate ring.
-/

@[expose] public section
noncomputable section

open MvPolynomial
open scoped ENat

namespace TR31

section PolynomialImage

variable {K ι σ : Type} [Field K] [Infinite K]

/-- Evaluation of a family of coordinate polynomials. -/
def polynomialMap (F : ι → MvPolynomial σ K) (x : σ → K) (i : ι) : K :=
  aeval x (F i)

theorem vanishingIdeal_polynomialImage (F : ι → MvPolynomial σ K) :
    vanishingIdeal K (zariskiClosure K (Set.range (polynomialMap F))) =
      RingHom.ker (aeval F : MvPolynomial ι K →ₐ[K] MvPolynomial σ K) := by
  rw [vanishingIdeal_zariskiClosure]
  ext f
  rw [mem_vanishingIdeal_iff, RingHom.mem_ker]
  constructor
  · intro h
    apply MvPolynomial.funext
    intro x
    rw [← aeval_eq_eval, comp_aeval_apply, map_zero]
    exact h _ ⟨x, rfl⟩
  · rintro h _ ⟨x, rfl⟩
    change aeval (fun i => aeval x (F i)) f = 0
    rw [← comp_aeval_apply, h, map_zero]

/-- A coordinate ring isomorphism, with no algebraic independence hypothesis. -/
def polynomialImageEquiv (F : ι → MvPolynomial σ K) :
    (MvPolynomial ι K ⧸ vanishingIdeal K (zariskiClosure K (Set.range (polynomialMap F)))) ≃ₐ[K]
      Algebra.adjoin K (Set.range F) := by
  rw [vanishingIdeal_polynomialImage, Algebra.adjoin_range_eq_range_aeval]
  exact Ideal.quotientKerEquivRange (aeval F : MvPolynomial ι K →ₐ[K] MvPolynomial σ K)

theorem polynomialImageDim_eq_trdeg [Finite ι] (F : ι → MvPolynomial σ K) :
    ringKrullDim (MvPolynomial ι K ⧸
      vanishingIdeal K (zariskiClosure K (Set.range (polynomialMap F)))) =
      (Algebra.trdeg K (Algebra.adjoin K (Set.range F))).toNat := by
  let _ : Algebra.FiniteType K (Algebra.adjoin K (Set.range F)) :=
    Algebra.FiniteType.adjoin_of_finite (Set.finite_range F)
  rw [ringKrullDim_eq_of_ringEquiv (polynomialImageEquiv F).toRingEquiv,
    TauCeti.ringKrullDim_eq_toNat_trdeg K (Algebra.adjoin K (Set.range F))]

end PolynomialImage

/-- Indices for the standard exterior basis. -/
abbrev Rows (p N : ℕ) := Set.powersetCard (Fin N) p

/-- Matrix number, ambient coordinate, then column number. -/
abbrev Param (p N s : ℕ) := Fin s × Fin N × Fin p

/-- Column vectors are elements of the standard complex vector space. -/
abbrev Wedge (p N : ℕ) := ↥(⋀[ℂ]^p (Fin N → ℂ))

theorem wedge_finrank (p N : ℕ) :
    Module.finrank ℂ (Wedge p N) = N.choose p := by
  rw [exteriorPower.finrank_eq, Module.finrank_pi, Fintype.card_fin]

theorem rows_card (p N : ℕ) :
    Fintype.card (Rows p N) = N.choose p := by
  rw [← Nat.card_eq_fintype_card, Set.powersetCard.card, Nat.card_fin]

/-- The Plücker coordinates, defined through an actual linear equivalence. -/
def plucker (p N : ℕ) : Wedge p N ≃ₗ[ℂ] (Rows p N → ℂ) :=
  ((Pi.basisFun ℂ (Fin N)).exteriorPower p).equivFun

/-- The cone of decomposable exterior tensors, including the zero tensor when p>0. -/
def cone (p N : ℕ) : Set (Wedge p N) :=
  Set.range (exteriorPower.ιMulti ℂ p : (Fin p → Fin N → ℂ) → Wedge p N)

/-- The set of s-fold sums before closure, in the exterior power itself. -/
def coneSums (p N s : ℕ) : Set (Wedge p N) :=
  {z | ∃ u : Fin s → Wedge p N, (∀ j, u j ∈ cone p N) ∧ ∑ j, u j = z}

/-- The affine border-rank variety in the standard exterior basis. -/
def secant (p N s : ℕ) : Set (Rows p N → ℂ) :=
  zariskiClosure ℂ (plucker p N '' coneSums p N s)

/-- The dimension of the affine variety cut out by all the equations above. -/
def secantDim (p N s : ℕ) : WithBot ℕ∞ :=
  ringKrullDim (MvPolynomial (Rows p N) ℂ ⧸ vanishingIdeal ℂ (secant p N s))

def expectedDim (p N s : ℕ) : ℕ :=
  min (N.choose p) (s * (p * (N - p) + 1))

def predictedDim (p N s : ℕ) : ℕ :=
  match p, N, s with
  | 3, 7, 3 => 34
  | 4, 8, 3 => 50
  | 4, 8, 4 => 64
  | 3, 9, 4 => 74
  | _, _, _ => expectedDim p N s

/-- Conjecture 4.1 of Baur, Draisma and de Graaf. This is a proposition,
not a declaration of a proof. -/
def FourExceptionConjecture : Prop :=
  ∀ p N s : ℕ, 3 ≤ p → 2 * p ≤ N → 1 ≤ s → secantDim p N s = predictedDim p N s

/-- The j-th matrix restricted to a set of p rows, in increasing order. -/
def minorMatrix {p N s : ℕ} {R : Type} (x : Param p N s → R) (j : Fin s) (I : Rows p N) :
    Matrix (Fin p) (Fin p) R :=
  Matrix.of fun a b => x (j, Set.powersetCard.ofFinEmbEquiv.symm I a, b)

/-- The polynomial family defining the sum parametrization. -/
def pluckerSum (p N s : ℕ) (I : Rows p N) : MvPolynomial (Param p N s) ℂ :=
  ∑ j : Fin s, (minorMatrix X j I).det

variable {p N s : ℕ}

theorem plucker_wedge (v : Fin p → Fin N → ℂ) (I : Rows p N) :
    plucker p N (exteriorPower.ιMulti ℂ p v) I =
      (Matrix.of fun a b => v b (Set.powersetCard.ofFinEmbEquiv.symm I a)).det := by
  rw [plucker, Module.Basis.equivFun_apply, exteriorPower.basis_repr_apply,
    exteriorPower.ιMultiDual_apply_ιMulti, ← Matrix.det_transpose]
  simp only [Module.Basis.coord_apply, Pi.basisFun_repr]
  rfl

theorem polynomialMap_pluckerSum (x : Param p N s → ℂ) (I : Rows p N) :
    polynomialMap (pluckerSum p N s) x I = ∑ j, (minorMatrix x j I).det := by
  unfold polynomialMap pluckerSum
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [AlgHom.map_det]
  congr 1
  ext a b
  exact aeval_X x _

theorem polynomialMap_eq_plucker_sum (x : Param p N s → ℂ) :
    polynomialMap (pluckerSum p N s) x = plucker p N
      (∑ j : Fin s, exteriorPower.ιMulti ℂ p fun b a => x (j, a, b)) := by
  funext I
  rw [polynomialMap_pluckerSum, map_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun j _ => (plucker_wedge (fun b a => x (j, a, b)) I).symm

theorem plucker_coneSums (p N s : ℕ) :
    plucker p N '' coneSums p N s = Set.range (polynomialMap (pluckerSum p N s)) := by
  ext y
  constructor
  · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    choose v hv using hu
    refine ⟨fun t => v t.1 t.2.2 t.2.1, ?_⟩
    rw [polynomialMap_eq_plucker_sum]
    exact congrArg (plucker p N) (Finset.sum_congr rfl fun j _ => hv j)
  · rintro ⟨x, rfl⟩
    rw [polynomialMap_eq_plucker_sum]
    exact ⟨_, ⟨_, fun j => ⟨fun b a => x (j, a, b), rfl⟩, rfl⟩, rfl⟩

theorem secant_eq_closure (p N s : ℕ) :
    secant p N s = zariskiClosure ℂ (Set.range (polynomialMap (pluckerSum p N s))) := by
  rw [secant, plucker_coneSums]

theorem secantDim_eq_trdeg (p N s : ℕ) :
    secantDim p N s =
      (Algebra.trdeg ℂ (Algebra.adjoin ℂ (Set.range (pluckerSum p N s)))).toNat := by
  rw [secantDim, secant_eq_closure]
  exact polynomialImageDim_eq_trdeg _

end TR31

