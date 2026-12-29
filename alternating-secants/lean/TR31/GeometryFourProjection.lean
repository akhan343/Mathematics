module

public import TR31.GeometryOverlap
public import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Three shared variations of the fourth tangent in format (4,8)

Use Cramer's rule for each pair among the other three frames. This gives two
blocks whose sum is the chosen frame scaled by the pair determinant. Taking a
difference as before produces a tangent vector in the intersection. The
construction is polynomial and can be specialized to test independence.
-/

@[expose] public section
noncomputable section
namespace TR31.Four
open Module exteriorPower

abbrev V (R : Type) := Fin 8 → R
abbrev Xs (R : Type) := Param 4 8 4 → R
abbrev P := Fin 4
abbrev Q := Fin 4 ⊕ Fin 4
abbrev Pair := Fin 3 × Fin 3

def idx : Q ≃ Fin 8 := finSumFinEquiv

variable {R K S : Type}

def v (x : Xs R) (i : P) (j : P) (a : Fin 8) : R := x (i,a,j)

def block (x : Xs R) (t : Pair) (c : Q) : V R :=
  Sum.elim (v x t.1.succ) (v x t.2.succ) c

def B (x : Xs R) (t : Pair) : Matrix Q Q R :=
  Matrix.of fun a c => block x t c (idx a)

variable [CommRing R] [CommRing S] [Field K]

def projected (x : Xs R) (t : Pair) (h : P → Q) (j : P) (a : Fin 8) : R :=
  ∑ b, (B x t).cramer (v x 0 j ∘ idx) (h b) * block x t (h b) a

def scaled (x : Xs R) (t : Pair) (j : P) (a : Fin 8) : R := (B x t).det * v x 0 j a

theorem sum_projected (x : Xs R) (t : Pair) (j : P) :
    projected x t Sum.inl j + projected x t Sum.inr j = scaled x t j := by
  funext a
  obtain ⟨b,rfl⟩ := idx.surjective a
  have he := congrFun ((B x t).mulVec_cramer (v x 0 j ∘ idx)) b
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Pi.smul_apply,
    smul_eq_mul, Function.comp_apply] at he
  rw [Pi.add_apply, scaled, ← he]
  unfold projected
  congr 1 <;> exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

def overlap (x : Xs R) (t : Pair) : ⋀[R]^4 (V R) :=
  variation R (scaled x t) (projected x t Sum.inl) -
  variation R (scaled x t) (projected x t Sum.inr)

theorem projected_mem (x : Xs K) (t : Pair) (h : P → Q) (i : P)
    (hv : ∀ j, block x t (h j) = v x i j) (j : P) :
    projected x t h j ∈ Submodule.span K (Set.range (v x i)) := by
  apply (Submodule.mem_span_range_iff_exists_fun K).mpr
  refine ⟨fun b => (B x t).cramer (v x 0 j ∘ idx) (h b), ?_⟩
  funext a
  simp only [projected, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hv]

private theorem variation_scaled_mem (x : Xs K) (t : Pair) (w : P → V K) :
    variation K (scaled x t) w ∈ wedgeTangent K (v x 0) := by
  apply Submodule.sum_mem
  intro l _
  apply mem_wedgeTangent_of_almost _ _ l
  intro j hj
  rw [Function.update_of_ne hj]
  exact Submodule.smul_mem _ (B x t).det (Submodule.subset_span ⟨j,rfl⟩)

theorem overlap_mem (x : Xs K) (t : Pair) :
    overlap x t ∈ wedgeTangent K (v x 0) ⊓ ⨆ i : Fin 3, wedgeTangent K (v x i.succ) := by
  refine ⟨Submodule.sub_mem _ (variation_scaled_mem _ _ _) (variation_scaled_mem _ _ _),?_⟩
  let f : Fin 2 → Fin 3 := ![t.1,t.2]
  let u : Fin 2 → P → V K := ![projected x t Sum.inl, projected x t Sum.inr]
  have hu : ∀ i j, u i j ∈ Submodule.span K (Set.range (v x (f i).succ)) := by
    refine Fin.cases (fun j => projected_mem x t Sum.inl t.1.succ (fun _ => rfl) j) ?_
    intro i j
    rw [show i = 0 from Subsingleton.elim _ _]
    exact projected_mem x t Sum.inr t.2.succ (fun _ => rfl) j
  have hs : (fun j => ∑ i, u i j) = scaled x t := by
    funext j
    rw [Fin.sum_univ_two]
    exact sum_projected _ _ _
  have he := block_difference_mem u (fun i => v x (f i).succ) 0 1 hu balancedOrAlmost42
  rw [hs] at he
  exact (iSup_le (fun i => le_iSup (fun a : Fin 3 => wedgeTangent K (v x a.succ)) (f i))) he

/-- The test at i replaces top coordinate i by bottom coordinate i. -/
def query (i b : P) : Fin 8 := if b = i then idx (.inr b) else idx (.inl b)

def test (R : Type) [CommRing R] (i : P) : Module.Dual R (⋀[R]^4 (V R)) :=
  alternatingMapToDual R (V R) 4 (fun b => LinearMap.proj (query i b))

def entry (x : Xs R) (i : P) (t : Pair) : R := test R i (overlap x t)

private theorem map_projected (f : R →+* S) (x : Xs R) (t : Pair) (h : P → Q)
    (j : P) (a : Fin 8) : f (projected x t h j a) = projected (f ∘ x) t h j a := by
  have hb : f.mapMatrix (B x t) = B (f ∘ x) t := by
    ext b c
    cases c <;> rfl
  have hh (c : Q) : f (block x t c a) = block (f ∘ x) t c a := by cases c <;> rfl
  unfold projected
  rw [map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [map_mul, hh, Matrix.cramer_apply, Matrix.cramer_apply, RingHom.map_det]
  congr 2
  ext k l
  by_cases he : l = h b
  · subst l
    simp [RingHom.mapMatrix_apply, v]
  · simpa only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.updateCol_ne he] using
      congrArg (fun M : Matrix Q Q S => M k l) hb

private theorem map_variation_test (f : R →+* S) (x : Xs R) (i : P) (t : Pair) (h : P → Q) :
    f (test R i (variation R (scaled x t) (projected x t h))) =
      test S i (variation S (scaled (f ∘ x) t) (projected (f ∘ x) t h)) := by
  have hb : f.mapMatrix (B x t) = B (f ∘ x) t := by
    ext b c
    cases c <;> rfl
  unfold test variation
  rw [map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [alternatingMapToDual_apply_ιMulti, alternatingMapToDual_apply_ιMulti, RingHom.map_det]
  congr 1
  ext a b
  by_cases e : a = l
  · subst a
    simp [RingHom.mapMatrix_apply, map_projected]
  · simp [RingHom.mapMatrix_apply, e, scaled, RingHom.map_det, hb, v]

theorem map_entry (f : R →+* S) (x : Xs R) (i : P) (t : Pair) :
    f (entry x i t) = entry (f ∘ x) i t := by
  unfold entry overlap
  rw [map_sub, map_sub, map_sub, map_variation_test, map_variation_test]

end TR31.Four

