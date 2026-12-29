module

public import TR31.Geometry
public import TR31.CompressionMatrix
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.LinearAlgebra.Vandermonde

/-!
# A spanning family of decomposable tensors

This is an affine chart of the classical Veronese inside the Grassmannian.
Represent an (N-p)-degree monic polynomial by its values on N distinct
nodes. Scale the rows of an N by p Vandermonde matrix by those values.
At the nodal polynomial on the complement of a p-subset, exactly its
Plücker coordinate survives.
-/

@[expose] public section
noncomputable section
namespace TR31.Compression
open Matrix MvPolynomial Set.powersetCard

variable {p N : ℕ}

def node (i : Fin N) : ℂ := i.val

theorem node_injective : Function.Injective (@node N) :=
  Nat.cast_injective.comp Fin.val_injective

def value (x : Fin (N-p) → ℂ) (i : Fin N) :=
  (∑ j, x j * node i ^ j.val) + node i ^ (N-p)

def sample (p N : ℕ) (x : Fin (N-p) → ℂ) : Wedge p N :=
  exteriorPower.ιMulti ℂ p (fun j i => value (p := p) x i * node i ^ j.val)

theorem sample_mem_cone (x : Fin (N-p) → ℂ) : sample p N x ∈ cone p N :=
  ⟨_,rfl⟩

def minorWeight (I : Rows p N) :=
  (vandermonde (node ∘ ofFinEmbEquiv.symm I)).det

theorem minorWeight_ne_zero (I : Rows p N) : minorWeight I ≠ 0 :=
  det_vandermonde_ne_zero_iff.mpr (node_injective.comp (ofFinEmbEquiv.symm I).injective)

theorem sample_coord (x : Fin (N-p) → ℂ) (I : Rows p N) :
    plucker p N (sample p N x) I =
      (∏ j, value (p := p) x (ofFinEmbEquiv.symm I j)) * minorWeight I := by
  rw [sample,plucker_wedge]
  exact det_mul_column (fun j => value (p := p) x (ofFinEmbEquiv.symm I j))
    (vandermonde (node ∘ ofFinEmbEquiv.symm I))

def onComplement (I : Rows p N) : Polynomial ℂ :=
  Lagrange.nodal I.valᶜ node

def interpolationPoint (I : Rows p N) : Fin (N-p) → ℂ :=
  fun j => (onComplement I).coeff j.val

theorem value_interpolationPoint (I : Rows p N) (i : Fin N) :
    value (p := p) (interpolationPoint I) i = (onComplement I).eval (node i) := by
  have hd : (onComplement I).natDegree = N-p := by
    rw [onComplement,Lagrange.natDegree_nodal,Finset.card_compl,Fintype.card_fin,I.property]
  have hm : (onComplement I).Monic := Lagrange.nodal_monic
  have hm' : (onComplement I).coeff (N-p) = 1 := by rw [← hd]; exact hm
  rw [Polynomial.eval_eq_sum_range,hd,Finset.sum_range_succ,hm',one_mul]
  unfold value interpolationPoint
  rw [← Fin.sum_univ_eq_sum_range]

theorem value_ne_zero_iff (I : Rows p N) (i : Fin N) :
    value (p := p) (interpolationPoint I) i ≠ 0 ↔ i ∈ I := by
  rw [value_interpolationPoint,onComplement]
  constructor
  · intro h
    by_contra hn
    exact h (Lagrange.eval_nodal_at_node (Finset.mem_compl.mpr hn))
  · intro hi
    apply Lagrange.eval_nodal_not_at_node
    intro j hj heq
    exact (Finset.mem_compl.mp hj) ((node_injective heq) ▸ hi)

theorem sample_coord_ne_zero_iff (I J : Rows p N) :
    plucker p N (sample p N (interpolationPoint I)) J ≠ 0 ↔ J = I := by
  rw [sample_coord,mul_ne_zero_iff,Finset.prod_ne_zero_iff]
  constructor
  · rintro ⟨h,-⟩
    apply Subtype.ext
    apply Finset.eq_of_subset_of_card_le _ (by rw [I.property,J.property])
    intro i hi
    obtain ⟨j,rfl⟩ := (mem_range_ofFinEmbEquiv_symm_iff_mem J i).mpr hi
    exact (value_ne_zero_iff _ _).mp (h j (Finset.mem_univ _))
  · rintro rfl
    refine ⟨fun j _ => (value_ne_zero_iff _ _).mpr ?_,minorWeight_ne_zero _⟩
    exact (mem_range_ofFinEmbEquiv_symm_iff_mem _ _).mp ⟨_,rfl⟩

def unitWedge (I : Rows p N) := (plucker p N).symm (Pi.single I 1)

theorem expand_wedge (w : Wedge p N) :
    w = ∑ I, plucker p N w I • unitWedge I := by
  apply (plucker p N).injective
  ext J
  simp [unitWedge,Finset.sum_apply,Pi.single_apply]

theorem unitWedge_eq_smul (I : Rows p N) :
    ∃ z : ℂ, unitWedge I = z • sample p N (interpolationPoint I) := by
  let w := sample p N (interpolationPoint I)
  refine ⟨(plucker p N w I)⁻¹,?_⟩
  change unitWedge I = _ • w
  apply (plucker p N).injective
  ext J
  by_cases h : J = I
  · have hne : plucker p N w I ≠ 0 := (sample_coord_ne_zero_iff I I).mpr rfl
    simp [unitWedge,h,hne]
  · have hz : plucker p N w J = 0 :=
      not_ne_iff.mp (fun hn => h ((sample_coord_ne_zero_iff _ _).mp hn))
    simp [unitWedge,h,hz]

end TR31.Compression
