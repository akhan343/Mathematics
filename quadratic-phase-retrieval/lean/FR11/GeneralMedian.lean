module

public import FR11.GeneralSharp

/-!
# Balancing the two signs of the spectrum

For a real space of Hermitian matrices of dimension at least two, there is
a nonzero member with at most floor(d/2) eigenvalues of either strict sign.
We prove closedness of an inertia condition by projecting a compact box of
normalized characteristic roots. No continuity of chosen eigenvectors enters.
-/

@[expose] public section
noncomputable section

open Matrix Complex
open scoped ComplexConjugate

namespace FR11.Stability

open Pauli

namespace Median

variable {d m n : ℕ}

def count (f : Fin d → ℝ) := (Finset.univ.filter fun i => 0 < f i).card

theorem count_neg_le (f : Fin d → ℝ) : count f + count (-f) ≤ d := by
  have h := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i => 0 < f i)
  simp only [Finset.card_univ, Fintype.card_fin] at h
  unfold count
  refine le_trans (Nat.add_le_add_left (Finset.card_le_card ?_) _) h.le
  apply Finset.monotone_filter_right
  intro i _ hi
  simp only [Pi.neg_apply] at hi
  linarith

theorem count_or (f : Fin d → ℝ) : count f ≤ d/2 ∨ count (-f) ≤ d/2 := by
  have h := count_neg_le f
  omega

theorem closed_count (d n : ℕ) : IsClosed {f : Fin d → ℝ | count f ≤ n} := by
  let S := (Finset.univ : Finset (Finset (Fin d))).filter fun s => s.card ≤ n
  have h : {f : Fin d → ℝ | count f ≤ n} =
      ⋃ s ∈ S, ⋂ i ∉ s, {f : Fin d → ℝ | f i ≤ 0} := by
    ext f
    simp only [Set.mem_iUnion,Set.mem_iInter,Set.mem_ofPred_eq,
      S,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · intro hf
      refine ⟨Finset.univ.filter fun i => 0 < f i,hf,?_⟩
      intro i
      simp
    · rintro ⟨s,hs,h⟩
      apply le_trans (Finset.card_le_card ?_) hs
      intro i hi
      exact by_contra fun he => not_le.mpr (Finset.mem_filter.mp hi).2 (h i he)
  rw [h]
  apply isClosed_biUnion_finset
  intro s _
  exact isClosed_iInter fun i => isClosed_iInter fun _ =>
    isClosed_le (continuous_apply i) continuous_const

def diagonalReal (f : Fin d → ℝ) : Mat d := diagonal (Complex.ofReal ∘ f)

theorem count_roots (f : Fin d → ℝ) :
    (diagonalReal f).charpoly.roots.countP (fun z => 0 < z.re) = count f := by
  have hr : (diagonalReal f).charpoly.roots =
      Multiset.map (Complex.ofReal ∘ f) Finset.univ.val := by
    rw [diagonalReal, charpoly_diagonal, Polynomial.roots_prod]
    · simp
    · exact Finset.prod_ne_zero_iff.mpr fun i _ => Polynomial.X_sub_C_ne_zero _
  rw [hr, Multiset.countP_map]
  simp only [Function.comp_apply, Complex.ofReal_re]
  rfl

theorem count_eq {f g : Fin d → ℝ}
    (h : (diagonalReal f).charpoly = (diagonalReal g).charpoly) : count f = count g := by
  rw [← count_roots, ← count_roots g, h]

theorem charpoly_eigenvalues {X : Mat d} (h : X.IsHermitian) :
    X.charpoly = (diagonalReal h.eigenvalues).charpoly := by
  rw [diagonalReal,charpoly_diagonal,h.charpoly_eq]
  rfl

theorem charpoly_neg_eigenvalues {X : Mat d} (h : X.IsHermitian) :
    (-X).charpoly = (diagonalReal (-h.eigenvalues)).charpoly := by
  have hneg : diagonalReal (-h.eigenvalues) = -diagonalReal h.eigenvalues := by
    unfold diagonalReal
    rw [diagonal_neg]
    congr 1
    funext i
    simp
  conv_lhs => rw [spectral X h, rotate, ← map_neg, Unitary.conjStarAlgAut_apply,
    charpoly_mul_comm, ← mul_assoc, Unitary.coe_star_mul_self, one_mul]
  rw [hneg]
  rfl

abbrev Box (d : ℕ) := Set.Icc (fun _ : Fin d => (-1 : ℝ)) (fun _ => (1 : ℝ))

def inertiaSet (d n : ℕ) : Set (Mat d) :=
  {X | ∃ f : Box d, count f.val ≤ n ∧
    X.charpoly = (diagonalReal ((1 + frob X) • f.val)).charpoly}

theorem continuous_frob : Continuous (frob : Mat d → ℝ) := by
  unfold frob
  exact continuous_finsetSum _ fun _ _ => continuous_finsetSum _ fun _ _ =>
    Complex.continuous_normSq.comp (continuous_id.matrix_elem _ _)

theorem closed_charpoly {E : Type*} [TopologicalSpace E] {X Y : E → Mat d}
    (hx : Continuous X) (hy : Continuous Y) :
    IsClosed {z | (X z).charpoly = (Y z).charpoly} := by
  have he : {z | (X z).charpoly = (Y z).charpoly} =
      ⋂ (t : ℂ), {z | det (scalar (Fin d) t - X z) = det (scalar (Fin d) t - Y z)} := by
    ext z
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, ← Matrix.eval_charpoly]
    exact ⟨fun h _ => by rw [h],Polynomial.funext⟩
  rw [he]
  exact isClosed_iInter fun _ =>
    isClosed_eq (continuous_const.sub hx).matrix_det (continuous_const.sub hy).matrix_det

theorem inertia_closed (d n : ℕ) : IsClosed (inertiaSet d n) := by
  let Q := Mat d × Box d
  let T : Q → Fin d → ℝ := fun z => (1 + frob z.1) • z.2.val
  let S : Set Q := {z | count z.2.val ≤ n ∧
    z.1.charpoly = (diagonalReal (T z)).charpoly}
  have ht : Continuous T :=
    (continuous_const.add (continuous_frob.comp continuous_fst)).smul
      (continuous_subtypeVal.comp continuous_snd)
  have hy : Continuous (fun z => diagonalReal (T z)) :=
    Continuous.matrix_diagonal (continuous_pi fun i => continuous_ofReal.comp
      ((continuous_apply i).comp ht))
  have hs : IsClosed S := (IsClosed.preimage (continuous_subtypeVal.comp continuous_snd)
    (closed_count d n)).inter (closed_charpoly continuous_fst hy)
  have he : inertiaSet d n = Prod.fst '' S := by
    ext X
    exact ⟨fun ⟨f,h⟩ => ⟨(X,f),h,rfl⟩, fun ⟨⟨_,f⟩,h,rfl⟩ => ⟨f,h⟩⟩
  rw [he]
  exact isClosedMap_fst_of_compactSpace _ hs

theorem inertia_iff {X : Mat d} {f : Fin d → ℝ}
    (hf : X.charpoly = (diagonalReal f).charpoly)
    (he : frob X = ∑ i, f i * f i) :
    X ∈ inertiaSet d n ↔ count f ≤ n := by
  have hn : 0 ≤ frob X := by rw [he]; exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have hp : 0 < 1 + frob X := by linarith
  constructor
  · rintro ⟨g,hg,h⟩
    rw [count_eq (hf.symm.trans h)]
    simpa [count, mul_pos_iff_of_pos_left hp] using hg
  · intro h
    have hb (i : Fin d) : f i * f i ≤ frob X := by
      rw [he]
      exact Finset.single_le_sum (f := fun i => f i * f i)
        (fun _ _ => mul_self_nonneg _) (Finset.mem_univ _)
    let g : Fin d → ℝ := fun i => f i / (1 + frob X)
    have hg : g ∈ Box d := by
      constructor
      · intro i
        exact (le_div_iff₀ hp).mpr (by nlinarith [hb i,sq_nonneg (f i + 1/2)])
      · intro i
        exact (div_le_iff₀ hp).mpr (by nlinarith [hb i,sq_nonneg (f i - 1/2)])
    have hid : (1 + frob X) • g = f := by
      funext i
      exact mul_div_cancel₀ _ hp.ne'
    refine ⟨⟨g,hg⟩,?_,?_⟩
    · change count g ≤ n
      simpa [count,g,div_pos_iff_of_pos_right hp] using h
    · change X.charpoly = (diagonalReal ((1 + frob X) • g)).charpoly
      rwa [hid]

theorem frob_spectrum {X : Mat d} (h : X.IsHermitian) :
    frob X = ∑ i, h.eigenvalues i * h.eigenvalues i := by
  rw [frob_trace h]
  conv_lhs => rw [spectral X h, rotate_trace]

theorem inertia_pos {X : Mat d} (h : X.IsHermitian) :
    X ∈ inertiaSet d n ↔ count h.eigenvalues ≤ n :=
  inertia_iff (charpoly_eigenvalues h) (frob_spectrum h)

theorem inertia_neg {X : Mat d} (h : X.IsHermitian) :
    -X ∈ inertiaSet d n ↔ count (-h.eigenvalues) ≤ n := by
  apply inertia_iff (charpoly_neg_eigenvalues h)
  rw [frob_trace h.neg, neg_mul_neg, ← frob_trace h, frob_spectrum h]
  simp

def analysis (A : Family ℂ d m) : Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ] (Fin m → ℝ) :=
  (LinearMap.snd ℝ ℝ (Fin m → ℝ)).comp (augmented A)

abbrev Null (A : Family ℂ d m) := LinearMap.ker (analysis A)

theorem nullity (A : Family ℂ d m) :
    d * d ≤ m + Module.finrank ℝ (Null A) := by
  have hr := (analysis A).range.finrank_le
  rw [Module.finrank_pi, Fintype.card_fin] at hr
  have hn := (analysis A).finrank_range_add_finrank_ker
  rw [Module.finrank_matrix, Module.finrank_self, Fintype.card_fin, mul_one] at hn
  exact hn.ge.trans (Nat.add_le_add_right hr _)

def represent (A : Family ℂ d m) : Null A →ₗ[ℝ] Mat d :=
  (hermitize d).comp (Null A).subtype

theorem represent_ne {A : Family ℂ d m} {x : Null A} (hx : x ≠ 0) :
    represent A x ≠ 0 := by
  intro he
  exact hx (Subtype.ext (hermitize_injective (he.trans (map_zero (hermitize d)).symm)))

theorem kernel {A : Family ℂ d m} (ha : ∀ i, (A i).IsHermitian) (x : Null A) :
    linearMeasurement A (represent A x) = 0 := by
  funext i
  have he : (trace (A i * represent A x)).re = 0 :=
    congrFun (LinearMap.mem_ker.mp x.property) i
  change trace (A i * represent A x) = 0
  rw [← trace_mul_cast (ha i) (show (represent A x).IsHermitian from hermitize_hermitian _),
    he,ofReal_zero]

theorem balanced (A : Family ℂ d m) (hm : m + 1 < d*d) :
    ∃ x : Null A, x ≠ 0 ∧ represent A x ∈ inertiaSet d (d/2) ∧
      -represent A x ∈ inertiaSet d (d/2) := by
  have hd : 1 < Module.finrank ℝ (Null A) := by have := nullity A; omega
  have hc := isConnected_compl_singleton_of_one_lt_rank
    (Module.one_lt_rank_of_one_lt_finrank hd) (0 : Null A)
  let S := inertiaSet d (d/2)
  let T := represent A ⁻¹' S
  let T' := (-represent A) ⁻¹' S
  have ht : IsClosed T :=
    (inertia_closed _ _).preimage (represent A).continuous_of_finiteDimensional
  have ht' : IsClosed T' :=
    (inertia_closed _ _).preimage (-represent A).continuous_of_finiteDimensional
  have he : ({0} : Set (Null A))ᶜ ⊆ T ∪ T' := by
    intro x _
    have h : (represent A x).IsHermitian := hermitize_hermitian _
    exact (count_or h.eigenvalues).imp (inertia_pos h).mpr (inertia_neg h).mpr
  have hn : (({0} : Set (Null A))ᶜ ∩ T).Nonempty := by
    obtain ⟨x,hx⟩ := hc.nonempty
    rcases he hx with h|h
    · exact ⟨x,hx,h⟩
    · exact ⟨-x,neg_ne_zero.mpr (show x ≠ 0 from hx),by
        change represent A (-x) ∈ S
        rw [map_neg]
        exact h⟩
  have hn' : (({0} : Set (Null A))ᶜ ∩ T').Nonempty := by
    obtain ⟨x,hx,h⟩ := hn
    refine ⟨-x,neg_ne_zero.mpr (show x ≠ 0 from hx),?_⟩
    change -represent A (-x) ∈ S
    rwa [map_neg, neg_neg]
  exact isPreconnected_closed_iff.mp hc.isPreconnected T T' ht ht' he hn hn'

end Median
end FR11.Stability
