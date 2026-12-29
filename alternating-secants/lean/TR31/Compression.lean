module

public import TR31.CompressionCount
public import TR31.Propagation

/-!
# Limits of the linear rank method at the critical secants

For N at or above the numerical cutoff, the usual rank bound obtained by
subadditivity from the decomposable cone holds on the entire exterior
space at both critical ranks. It gives no equation cutting down the ambient
space. We also bound the ranks of block matrices with entries from the
same matrix space, using the common compression of that space.
-/
@[expose] public section
noncomputable section
namespace TR31.Compression
open Matrix Module

variable {p N r s : ℕ} {ι κ τ : Type}

def pack (τ : Type) (U : Submodule ℂ (κ → ℂ)) : (τ → U) →ₗ[ℂ] (τ × κ → ℂ) where
  toFun u i := (u i.1).val i.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma pack_injective (τ : Type) (U : Submodule ℂ (κ → ℂ)) : Function.Injective (pack τ U) := by
  intro u v h
  ext i j
  exact congrFun h (i,j)

lemma pack_mem (U : Submodule ℂ (κ → ℂ)) (x : τ × κ → ℂ) :
    x ∈ (pack τ U).range ↔ ∀ i, (fun j => x (i,j)) ∈ U := by
  constructor
  · rintro ⟨u,rfl⟩ i
    exact (u i).property
  · intro h
    exact ⟨fun i => ⟨_,h i⟩,rfl⟩

variable [Fintype τ] [Fintype ι] [Fintype κ]

omit [Fintype ι] in
lemma pack_finrank (τ : Type) [Fintype τ] (U : Submodule ℂ (κ → ℂ)) :
    finrank ℂ (pack τ U).range = Fintype.card τ * finrank ℂ U := by
  rw [LinearMap.finrank_range_of_inj (pack_injective _ _),Module.finrank_pi_fintype]
  simp

/-- A square array of blocks. Each individual block can be an arbitrary
member of the image of the same flattening. -/
def blocks (L : Wedge p N →ₗ[ℂ] Matrix ι κ ℂ) (w : τ → τ → Wedge p N) :
    Matrix (τ × ι) (τ × κ) ℂ :=
  Matrix.of fun i j => L (w i.1 j.1) i.2 j.2

omit [Fintype ι] in
lemma compresses_blocks (L : Wedge p N →ₗ[ℂ] Matrix ι κ ℂ)
    (w : τ → τ → Wedge p N)
    {U : Submodule ℂ (κ → ℂ)} {V : Submodule ℂ (ι → ℂ)}
    (h : ∀ t, Compresses U V (L t)) :
    Compresses (pack τ U).range (pack τ V).range (blocks L w) := by
  intro x hx
  apply (pack_mem _ _).mpr
  intro i
  have heq : (fun j => (blocks L w *ᵥ x) (i,j)) =
      ∑ t, L (w i t) *ᵥ (fun l => x (t,l)) := by
    ext j
    simp [blocks,mulVec,dotProduct,Fintype.sum_prod_type,Finset.sum_apply]
  rw [heq]
  exact V.sum_mem fun t _ => h _ _ ((pack_mem _ _).mp hx t)

/-- The same bound per block holds after arbitrary matrix amplification. -/
theorem block_rank_bound (L : Wedge p N →ₗ[ℂ] Matrix ι κ ℂ)
    (hr : ∀ x ∈ cone p N, (L x).rank ≤ r) (hp : 0 < p) (w : τ → τ → Wedge p N) :
    (blocks L w).rank ≤ Fintype.card τ * (r * bound p N) := by
  obtain ⟨U,V,hU,hV,h⟩ := common (k := p/2) (b := (p-1)/2) L hr (by omega)
  refine (rank_le_of_compresses (compresses_blocks L w h)).trans ?_
  rw [pack_finrank,pack_finrank,Fintype.card_prod,← Nat.mul_sub,← Nat.mul_add,bound,
    Nat.mul_add r]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add hV hU)

omit [Fintype τ] in
/-- At either critical rank, all matrix flattening tests obtained by
subadditivity from rank r on decomposables are identically satisfied. -/
theorem critical_rank (L : Wedge p N →ₗ[ℂ] Matrix ι κ ℂ)
    (hr : ∀ x ∈ cone p N, (L x).rank ≤ r) (hp : 3 ≤ p) (hn : 2*p ≤ N)
    (hc : cutoff p ≤ N) (hs : criticalLow p N ≤ s) (w : Wedge p N) :
    (L w).rank ≤ r * s :=
  (rank_bound L hr (by omega) w).trans
    (Nat.mul_le_mul_left _ ((bound_le_critical hp hn hc).trans hs))

omit [Fintype τ] in
/-- In particular all proposed (r s + 1)-minors vanish on all tensors. -/
theorem critical_minor (L : Wedge p N →ₗ[ℂ] Matrix ι κ ℂ)
    (hr : ∀ x ∈ cone p N, (L x).rank ≤ r) (hp : 3 ≤ p) (hn : 2*p ≤ N)
    (hc : cutoff p ≤ N) (hs : criticalLow p N ≤ s) (w : Wedge p N)
    (a : Fin (r*s+1) → ι) (c : Fin (r*s+1) → κ) :
    ((L w).submatrix a c).det = 0 := by
  by_contra hne
  have he := ((L w).rank_submatrix_le a c).trans (critical_rank L hr hp hn hc hs w)
  rw [rank_of_det_ne_zero hne,Fintype.card_fin] at he
  omega

end TR31.Compression
