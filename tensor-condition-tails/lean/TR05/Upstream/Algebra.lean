import TR05.Upstream.Frames
/- Adaptation of OpenProblemsInNLA TR-06. Original notices below.
See lean/NOTICE.md for source and modifications. -/
set_option linter.all false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 2048

-- NLA.TR06.Complexification
section
/-
Copyright (c) 2026 George Stepaniants. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: George Stepaniants

Department of Computing and Mathematical Sciences, California Institute of
Technology. Original TR-06 mathematical proof: Matthew J. Colbrook.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators
namespace NLA.TR06
variable {d : ℕ} {n : Fin d → ℕ}

/-- Coordinatewise scalar extension; the original real tensor is recoverable. -/
def complexify (A : Tensor ℝ d n) : Tensor ℂ d n :=
  WithLp.toLp 2 (fun q => (A q : ℂ))

@[simp] theorem complexify_apply (A : Tensor ℝ d n) (q : TensorIndex d n) :
    complexify A q = (A q : ℂ) := rfl

theorem complexify_injective : Function.Injective (complexify (d := d) (n := n)) := by
  intro A B h
  ext q
  exact Complex.ofReal_injective (congrArg (fun x : Tensor ℂ d n => x q) h)

@[simp] theorem complexify_zero : complexify (0 : Tensor ℝ d n) = 0 := by
  ext q
  simp [complexify]

@[simp] theorem complexify_add (A B : Tensor ℝ d n) :
    complexify (A + B) = complexify A + complexify B := by
  ext q
  simp [complexify]

@[simp] theorem complexify_sum {ι : Type*} (s : Finset ι) (a : ι → Tensor ℝ d n) :
    complexify (∑ i ∈ s, a i) = ∑ i ∈ s, complexify (a i) := by
  ext q
  simp [complexify]

@[simp] theorem complexify_pureTensor (u : (j : Fin d) → Fin (n j) → ℝ) :
    complexify (pureTensor u) = pureTensor (fun j i => (u j i : ℂ)) := by
  ext q
  simp [complexify, pureTensor]

theorem complexify_rankOne {A : Tensor ℝ d n} (hA : RankOne A) :
    RankOne (complexify A) := by
  constructor
  · intro hzero
    apply hA.1
    apply complexify_injective
    simpa only [complexify_zero] using hzero
  · obtain ⟨u, hu⟩ := hA.2
    exact ⟨fun j i => (u j i : ℂ), by rw [← complexify_pureTensor, hu]⟩

theorem complexify_decomposes {r : ℕ} {a : Fin r → Tensor ℝ d n} {A : Tensor ℝ d n}
    (ha : Decomposes a A) : Decomposes (fun i => complexify (a i)) (complexify A) := by
  refine ⟨fun i => complexify_rankOne (ha.1 i), ?_⟩
  rw [← complexify_sum, ha.2]

/-- Real exactness follows when a real decomposition exists and its
complexification has the same exact rank. This asserts no universal rank equality. -/
theorem exactRank_of_complexify {r : ℕ} {A : Tensor ℝ d n}
    (hreal : ∃ a : Fin r → Tensor ℝ d n, Decomposes a A)
    (hcomplex : ExactRank r (complexify A)) : ExactRank r A := by
  refine ⟨hreal, ?_⟩
  intro m hm ⟨a, ha⟩
  exact hcomplex.2 m hm ⟨fun i => complexify (a i), complexify_decomposes ha⟩

theorem identifiable_of_complexify {r : ℕ} {A : Tensor ℝ d n}
    (hcomplex : Identifiable r (complexify A)) : Identifiable r A := by
  intro a b ha hb
  obtain ⟨σ, hσ⟩ := hcomplex (fun i => complexify (a i))
    (fun i => complexify (b i)) (complexify_decomposes ha) (complexify_decomposes hb)
  exact ⟨σ, fun i => complexify_injective (hσ i)⟩

theorem exact_identifiable_of_complexify {r : ℕ} {A : Tensor ℝ d n}
    (hreal : ∃ a : Fin r → Tensor ℝ d n, Decomposes a A)
    (hcomplex : ExactRank r (complexify A) ∧ Identifiable r (complexify A)) :
    ExactRank r A ∧ Identifiable r A :=
  ⟨exactRank_of_complexify hreal hcomplex.1, identifiable_of_complexify hcomplex.2⟩

end NLA.TR06

end
end

-- NLA.TR06.SegreBoundary
section
/-
Copyright (c) 2026 George Stepaniants. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: George Stepaniants

Department of Computing and Mathematical Sciences, California Institute of
Technology. Original TR-06 mathematical proof: Matthew J. Colbrook.
Proposed auxiliary statement boundary only: no theorem proofs are implemented.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators
namespace NLA.TR06.Segre

/-- One amplitude and all non-anchor factor entries for each summand. -/
abbrev Coordinate {d : ℕ} {n : Fin d → ℕ} {r : ℕ}
    (q₀ : Fin r → TensorIndex d n) :=
  (i : Fin r) × Option ((j : Fin d) × {u : Fin (n j) // u ≠ q₀ i j})

/-- Actual Euclidean coordinate space, not the redundant factor-vector space. -/
abbrev Parameter (𝕜 : Type*) [RCLike 𝕜] {d : ℕ} {n : Fin d → ℕ} {r : ℕ}
    (q₀ : Fin r → TensorIndex d n) := EuclideanSpace 𝕜 (Coordinate q₀)

variable {𝕜 : Type*} [RCLike 𝕜] {d : ℕ} {n : Fin d → ℕ} {r : ℕ}

def factor (q₀ : Fin r → TensorIndex d n) (z : Parameter 𝕜 q₀)
    (i : Fin r) (j : Fin d) (u : Fin (n j)) : 𝕜 :=
  if h : u = q₀ i j then 1 else z ⟨i, some ⟨j, ⟨u, h⟩⟩⟩

def summands (q₀ : Fin r → TensorIndex d n) (z : Parameter 𝕜 q₀) :
    Fin r → Tensor 𝕜 d n :=
  fun i => z ⟨i, none⟩ • pureTensor (factor q₀ z i)

def sum (q₀ : Fin r → TensorIndex d n) (z : Parameter 𝕜 q₀) : Tensor 𝕜 d n :=
  ∑ i, summands q₀ z i

def factorPolynomial (𝕜 : Type*) [RCLike 𝕜]
    (q₀ : Fin r → TensorIndex d n) (i : Fin r) (j : Fin d) (u : Fin (n j)) :
    MvPolynomial (Coordinate q₀) 𝕜 :=
  if h : u = q₀ i j then 1 else MvPolynomial.X ⟨i, some ⟨j, ⟨u, h⟩⟩⟩

def summandPolynomial (𝕜 : Type*) [RCLike 𝕜]
    (q₀ : Fin r → TensorIndex d n) (i : Fin r) (q : TensorIndex d n) :
    MvPolynomial (Coordinate q₀) 𝕜 :=
  MvPolynomial.X ⟨i, none⟩ * ∏ j, factorPolynomial 𝕜 q₀ i j (q j)

def sumPolynomial (𝕜 : Type*) [RCLike 𝕜]
    (q₀ : Fin r → TensorIndex d n) (q : TensorIndex d n) :
    MvPolynomial (Coordinate q₀) 𝕜 := ∑ i, summandPolynomial 𝕜 q₀ i q

def pullback (q₀ : Fin r → TensorIndex d n) (p : MvPolynomial (TensorIndex d n) 𝕜) :
    MvPolynomial (Coordinate q₀) 𝕜 :=
  MvPolynomial.bind₁ (sumPolynomial 𝕜 q₀) p

def amplitudesPolynomial (𝕜 : Type*) [RCLike 𝕜]
    (q₀ : Fin r → TensorIndex d n) : MvPolynomial (Coordinate q₀) 𝕜 :=
  ∏ i : Fin r, MvPolynomial.X ⟨i, none⟩

/-- Required exact coordinate count and dimension, for every prescribed pattern. -/
def DimensionStatement : Prop :=
  ∀ (d : ℕ) (n : Fin d → ℕ) (r : ℕ) (q₀ : Fin r → TensorIndex d n),
    Fintype.card (Coordinate q₀) = expectedDimension d n r ∧
    Module.finrank ℝ (Parameter ℝ q₀) = expectedDimension d n r ∧
    Module.finrank ℂ (Parameter ℂ q₀) = expectedDimension d n r

/-- Polynomial formulas must evaluate to the actual tensor maps. -/
def EvaluationStatement : Prop :=
  ∀ (𝕜 : Type*) [RCLike 𝕜] (d : ℕ) (n : Fin d → ℕ) (r : ℕ)
    (q₀ : Fin r → TensorIndex d n) (z : Parameter 𝕜 q₀),
    (∀ i q, MvPolynomial.eval (fun c => z c) (summandPolynomial 𝕜 q₀ i q) =
      summands q₀ z i q) ∧
    (∀ q, MvPolynomial.eval (fun c => z c) (sumPolynomial 𝕜 q₀ q) = sum q₀ z q) ∧
    (∀ p : MvPolynomial (TensorIndex d n) 𝕜,
      MvPolynomial.eval (fun c => z c) (pullback q₀ p) =
        MvPolynomial.eval (fun q => sum q₀ z q) p)

/-- Positive mode count lets one absorb amplitude into one factor. -/
def DecompositionStatement : Prop :=
  ∀ (𝕜 : Type*) [RCLike 𝕜] (d : ℕ) (n : Fin d → ℕ) (r : ℕ)
    (_hd : 0 < d) (q₀ : Fin r → TensorIndex d n) (z : Parameter 𝕜 q₀),
    (∀ i, z ⟨i, none⟩ ≠ 0) →
      Decomposes (summands q₀ z) (sum q₀ z) ∧
      (∀ i, summands q₀ z i (q₀ i) = z ⟨i, none⟩)

/-- Every actual decomposition with these nonzero pivots is represented. -/
def RepresentationStatement : Prop :=
  ∀ (𝕜 : Type*) [RCLike 𝕜] (d : ℕ) (n : Fin d → ℕ) (r : ℕ)
    (q₀ : Fin r → TensorIndex d n) (a : Fin r → Tensor 𝕜 d n),
    (∀ i, RankOne (a i)) → (∀ i, a i (q₀ i) ≠ 0) →
      ∃ z : Parameter 𝕜 q₀, (∀ i, z ⟨i, none⟩ ≠ 0) ∧ summands q₀ z = a

/-- The witness need not use the prescribed pivots; the conclusion is required
for EVERY prescribed pivot pattern. No genericity/exact-rank hypothesis is added. -/
def NonzeroPullbackStatement : Prop :=
  ∀ (d : ℕ) (n : Fin d → ℕ) (r : ℕ)
    (q₀ : Fin r → TensorIndex d n) (p : MvPolynomial (TensorIndex d n) ℂ)
    (A : Tensor ℂ d n) (a : Fin r → Tensor ℂ d n),
    Decomposes a A → MvPolynomial.eval (fun q => A q) p ≠ 0 →
      pullback q₀ p ≠ 0 ∧ amplitudesPolynomial ℂ q₀ * pullback q₀ p ≠ 0

/-- A real decoded decomposition exists with all amplitudes nonzero and the
same polynomial nonvanishing, in each prescribed exact-dimensional pattern. -/
def RealWitnessStatement : Prop :=
  ∀ (d : ℕ) (n : Fin d → ℕ) (r : ℕ) (_hd : 0 < d)
    (q₀ : Fin r → TensorIndex d n) (p : MvPolynomial (TensorIndex d n) ℂ)
    (A : Tensor ℂ d n) (a : Fin r → Tensor ℂ d n),
    Decomposes a A → MvPolynomial.eval (fun q => A q) p ≠ 0 →
      ∃ z : Parameter ℝ q₀,
        (∀ i, z ⟨i, none⟩ ≠ 0) ∧
        Decomposes (summands q₀ z) (sum q₀ z) ∧
        MvPolynomial.eval (fun q => complexify (sum q₀ z) q) p ≠ 0







end NLA.TR06.Segre

end
end

-- NLA.TR06.SegreCoordinates
section
/-
Copyright (c) 2026 George Stepaniants. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: George Stepaniants

Department of Computing and Mathematical Sciences, California Institute of
Technology. Original TR-06 mathematical proof: Matthew J. Colbrook.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators
namespace NLA.TR06.Segre
variable {𝕜 : Type*} [RCLike 𝕜] {d : ℕ} {n : Fin d → ℕ} {r : ℕ}

theorem card_coordinate (q₀ : Fin r → TensorIndex d n) :
    Fintype.card (Coordinate q₀) = expectedDimension d n r := by
  simp only [Coordinate, Fintype.card_sigma, Fintype.card_option]
  have hcard (i : Fin r) (j : Fin d) :
      Fintype.card {u : Fin (n j) // u ≠ q₀ i j} = n j - 1 := by
    rw [Fintype.card_subtype_compl]
    simp
  simp_rw [hcard]
  simp [expectedDimension, Nat.add_comm]

theorem dimension_statement : DimensionStatement := by
  intro d n r q₀
  refine ⟨card_coordinate q₀, ?_, ?_⟩
  · change Module.finrank ℝ (EuclideanSpace ℝ (Coordinate q₀)) = _
    rw [finrank_euclideanSpace]
    exact card_coordinate q₀
  · change Module.finrank ℂ (EuclideanSpace ℂ (Coordinate q₀)) = _
    rw [finrank_euclideanSpace]
    exact card_coordinate q₀

@[simp] theorem eval_factorPolynomial (q₀ : Fin r → TensorIndex d n)
    (z : Parameter 𝕜 q₀) (i : Fin r) (j : Fin d) (u : Fin (n j)) :
    MvPolynomial.eval (fun c => z c) (factorPolynomial 𝕜 q₀ i j u) = factor q₀ z i j u := by
  simp only [factorPolynomial, factor]
  split_ifs <;> simp

@[simp] theorem eval_summandPolynomial (q₀ : Fin r → TensorIndex d n)
    (z : Parameter 𝕜 q₀) (i : Fin r) (q : TensorIndex d n) :
    MvPolynomial.eval (fun c => z c) (summandPolynomial 𝕜 q₀ i q) = summands q₀ z i q := by
  simp [summandPolynomial, summands, pureTensor]

@[simp] theorem eval_sumPolynomial (q₀ : Fin r → TensorIndex d n)
    (z : Parameter 𝕜 q₀) (q : TensorIndex d n) :
    MvPolynomial.eval (fun c => z c) (sumPolynomial 𝕜 q₀ q) = sum q₀ z q := by
  simp [sumPolynomial, sum]

@[simp] theorem eval_pullback (q₀ : Fin r → TensorIndex d n)
    (z : Parameter 𝕜 q₀) (p : MvPolynomial (TensorIndex d n) 𝕜) :
    MvPolynomial.eval (fun c => z c) (pullback q₀ p) =
      MvPolynomial.eval (fun q => sum q₀ z q) p := by
  change MvPolynomial.eval₂Hom (RingHom.id 𝕜) (fun c => z c)
    (MvPolynomial.bind₁ (sumPolynomial 𝕜 q₀) p) = _
  rw [MvPolynomial.eval₂Hom_bind₁]
  change MvPolynomial.eval (fun q => MvPolynomial.eval (fun c => z c)
    (sumPolynomial 𝕜 q₀ q)) p = _
  simp only [eval_sumPolynomial]

theorem evaluation_statement : EvaluationStatement := by
  intro 𝕜 _ d n r q₀ z
  exact ⟨eval_summandPolynomial q₀ z, eval_sumPolynomial q₀ z, eval_pullback q₀ z⟩

@[simp] theorem factor_pivot (q₀ : Fin r → TensorIndex d n)
    (z : Parameter 𝕜 q₀) (i : Fin r) (j : Fin d) : factor q₀ z i j (q₀ i j) = 1 := by
  simp [factor]

@[simp] theorem summands_pivot (q₀ : Fin r → TensorIndex d n)
    (z : Parameter 𝕜 q₀) (i : Fin r) : summands q₀ z i (q₀ i) = z ⟨i, none⟩ := by
  simp [summands, pureTensor]

/-- An amplitude is absorbed into one actual tensor factor. -/
theorem pureTensor_smul_mode (u : (j : Fin d) → Fin (n j) → 𝕜)
    (j₀ : Fin d) (t : 𝕜) :
    pureTensor (Function.update u j₀ (fun v => t * u j₀ v)) = t • pureTensor u := by
  ext q
  change (∏ j, (Function.update u j₀ (fun v => t * u j₀ v)) j (q j)) =
    t * ∏ j, u j (q j)
  calc
    _ = ∏ j, (if j = j₀ then t else 1) * u j (q j) := by
      apply Finset.prod_congr rfl
      intro j _
      by_cases h : j = j₀
      · subst j; simp
      · simp [h]
    _ = t * ∏ j, u j (q j) := by rw [Finset.prod_mul_distrib]; simp

theorem decomposes_decoded (hd : 0 < d) (q₀ : Fin r → TensorIndex d n)
    (z : Parameter 𝕜 q₀) (hz : ∀ i, z ⟨i, none⟩ ≠ 0) :
    Decomposes (summands q₀ z) (sum q₀ z) := by
  refine ⟨fun i => ⟨?_, ?_⟩, rfl⟩
  · intro h
    have hval := congrArg (fun A : Tensor 𝕜 d n => A (q₀ i)) h
    exact hz i (by simpa using hval)
  · refine ⟨Function.update (factor q₀ z i) ⟨0, hd⟩
      (fun v => z ⟨i, none⟩ * factor q₀ z i ⟨0, hd⟩ v), ?_⟩
    exact pureTensor_smul_mode (factor q₀ z i) ⟨0, hd⟩ (z ⟨i, none⟩)

theorem decomposition_statement : DecompositionStatement := by
  intro 𝕜 _ d n r hd q₀ z hz
  exact ⟨decomposes_decoded hd q₀ z hz, summands_pivot q₀ z⟩

/-- Normalize chosen actual tensor factors at the prescribed nonzero pivots.
No positive-mode assumption is needed for this representation direction. -/
theorem represented_of_nonzero_pivots (q₀ : Fin r → TensorIndex d n)
    (a : Fin r → Tensor 𝕜 d n) (ha : ∀ i, RankOne (a i))
    (hpivot : ∀ i, a i (q₀ i) ≠ 0) :
    ∃ z : Parameter 𝕜 q₀, (∀ i, z ⟨i, none⟩ ≠ 0) ∧ summands q₀ z = a := by
  classical
  choose u hu using fun i => (ha i).2
  have hp (i : Fin r) : pureTensor (u i) (q₀ i) ≠ 0 := by rw [hu]; exact hpivot i
  have hdenom (i : Fin r) (j : Fin d) : u i j (q₀ i j) ≠ 0 := by
    have hi := hp i
    change (∏ k, u i k (q₀ i k)) ≠ 0 at hi
    exact (Finset.prod_ne_zero_iff.mp hi) j (Finset.mem_univ j)
  let z : Parameter 𝕜 q₀ := WithLp.toLp 2 (fun t =>
    t.2.elim (a t.1 (q₀ t.1)) (fun v => u t.1 v.1 v.2.val / u t.1 v.1 (q₀ t.1 v.1)))
  have hzfactor (i : Fin r) (j : Fin d) (v : Fin (n j)) :
      factor q₀ z i j v = u i j v / u i j (q₀ i j) := by
    by_cases h : v = q₀ i j
    · subst v; simp [factor, hdenom]
    · simp [factor, h, z]
  refine ⟨z, hpivot, ?_⟩
  funext i
  ext q
  change a i (q₀ i) * (∏ j, factor q₀ z i j (q j)) = a i q
  simp_rw [hzfactor]
  rw [← hu i]
  change (∏ j, u i j (q₀ i j)) * (∏ j, u i j (q j) / u i j (q₀ i j)) =
    ∏ j, u i j (q j)
  rw [Finset.prod_div_distrib]
  exact mul_div_cancel₀ _ (hp i)

theorem representation_statement : RepresentationStatement := by
  intro 𝕜 _ d n r q₀ a ha hpivot
  exact represented_of_nonzero_pivots q₀ a ha hpivot

end NLA.TR06.Segre

end
end

-- NLA.TR06.ClosedFibers
section
/-
Copyright (c) 2026 George Stepaniants. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: George Stepaniants

Department of Computing and Mathematical Sciences, California Institute of
Technology. Original TR-06 mathematical proof: Matthew J. Colbrook.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Set
namespace NLA.TR06

variable {𝕜 : Type*} [RCLike 𝕜] {d : ℕ} {n : Fin d → ℕ}

/-- The closed-cone candidate includes its zero vertex. Closedness is a
separate obligation; this definition makes no topological assertion. -/
def rankAtMostOne (A : Tensor 𝕜 d n) : Prop := A = 0 ∨ RankOne A

/-- Actual ordered tensor tuples, including any zero summands. -/
def closedRankOneProduct (𝕜 : Type*) [RCLike 𝕜] (d : ℕ) (n : Fin d → ℕ) (r : ℕ) :
    Set (Fin r → Tensor 𝕜 d n) := {a | ∀ i, rankAtMostOne (a i)}

/-- The entire addition fiber in the closed rank-one product. -/
def closedAdditionFiber (r : ℕ) (A : Tensor 𝕜 d n) : Set (Fin r → Tensor 𝕜 d n) :=
  {a | a ∈ closedRankOneProduct 𝕜 d n r ∧ ∑ i, a i = A}

/-- Remove every zero summand by enumerating exactly the nonzero positions.
If any term vanishes the new length is strictly smaller, including all empty
index and zero-sum cases covered by these quantifiers. -/
theorem exists_decomposes_remove_zeros {r : ℕ} (a : Fin r → Tensor 𝕜 d n)
    (ha : ∀ i, rankAtMostOne (a i)) :
    ∃ m : ℕ, m ≤ r ∧ ((∃ i, a i = 0) → m < r) ∧
      ∃ b : Fin m → Tensor 𝕜 d n, Decomposes b (∑ i, a i) := by
  classical
  let I := {i : Fin r // a i ≠ 0}
  let m := Fintype.card I
  let e : I ≃ Fin m := Fintype.equivFin I
  let b : Fin m → Tensor 𝕜 d n := fun j => a (e.symm j)
  have hle : m ≤ r := by
    simpa only [Fintype.card_fin] using Fintype.card_subtype_le (fun i : Fin r => a i ≠ 0)
  have hlt : (∃ i, a i = 0) → m < r := by
    rintro ⟨i, hi⟩
    simpa only [Fintype.card_fin] using
      (Fintype.card_subtype_lt (p := fun i : Fin r => a i ≠ 0) (x := i) (not_ne_iff.mpr hi))
  refine ⟨m, hle, hlt, b, fun j => (ha (e.symm j)).resolve_left (e.symm j).property, ?_⟩
  have hzero : (∑ i : {i : Fin r // ¬a i ≠ 0}, a i) = 0 := by
    apply Finset.sum_eq_zero
    intro i _hi
    exact not_ne_iff.mp i.property
  have hsum : (∑ i : I, a i) = ∑ i : Fin r, a i := by
    have hsplit := Fintype.sum_subtype_add_sum_subtype (fun i : Fin r => a i ≠ 0) a
    rw [hzero, add_zero] at hsplit
    exact hsplit
  exact (Fintype.sum_equiv e.symm b (fun i : I => a i) (fun _ => rfl)).trans hsum

/-- Exact rank prevents a zero entry anywhere in the full closed-product fiber. -/
theorem rankOne_of_mem_closedAdditionFiber {r : ℕ} {A : Tensor 𝕜 d n}
    (hA : ExactRank r A) {a : Fin r → Tensor 𝕜 d n}
    (ha : a ∈ closedAdditionFiber r A) : ∀ i, RankOne (a i) := by
  intro i
  rcases ha.1 i with hzero | hnonzero
  · obtain ⟨m, _hle, hlt, b, hb⟩ := exists_decomposes_remove_zeros a ha.1
    have hm : m < r := hlt ⟨i, hzero⟩
    exact (hA.2 m hm ⟨b, ha.2 ▸ hb⟩).elim
  · exact hnonzero

/-- The closed-product fiber is finite and nonempty at every identifiable
exact-rank tensor. This concerns actual tensor tuples and includes r=0. -/
theorem closedAdditionFiber_finite_nonempty {r : ℕ} {A : Tensor 𝕜 d n}
    (hrank : ExactRank r A) (hident : Identifiable r A) :
    (closedAdditionFiber r A).Finite ∧ (closedAdditionFiber r A).Nonempty := by
  classical
  obtain ⟨a, ha⟩ := hrank.1
  constructor
  · apply (Set.finite_range (fun σ : Equiv.Perm (Fin r) => fun i => a (σ i))).subset
    intro b hb
    have hb' : Decomposes b A := ⟨rankOne_of_mem_closedAdditionFiber hrank hb, hb.2⟩
    obtain ⟨σ, hσ⟩ := hident a b ha hb'
    exact ⟨σ, funext (fun i => (hσ i).symm)⟩
  · exact ⟨a, (fun i => Or.inr (ha.1 i)), ha.2⟩

end NLA.TR06

end
end

-- NLA.TR06.SegreAlgebraDefinitions
section

set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Set
namespace NLA.TR06.Proposed

abbrev OrderedFactorIndex (d : ℕ) (n : Fin d → ℕ) (r : ℕ) :=
  Fin r × ((j : Fin d) × Fin (n j))

/-- Coordinate polynomials of actual ordered pure tensors in raw factor entries. -/
def segreCoordinatePolynomial {d : ℕ} {n : Fin d → ℕ} {r : ℕ}
    (iq : Fin r × TensorIndex d n) : MvPolynomial (OrderedFactorIndex d n r) ℂ :=
  ∏ j : Fin d, MvPolynomial.X (iq.1, ⟨j, iq.2 j⟩)

/-- The actual coordinate subalgebra in a polynomial domain, not the quotient
by a potentially nonradical list of point-set equations. -/
def segreSourceSubalgebra (d : ℕ) (n : Fin d → ℕ) (r : ℕ) :
    Subalgebra ℂ (MvPolynomial (OrderedFactorIndex d n r) ℂ) :=
  Algebra.adjoin ℂ (Set.range (segreCoordinatePolynomial (d := d) (n := n) (r := r)))

abbrev SegreSource (d : ℕ) (n : Fin d → ℕ) (r : ℕ) :=
  ↥(segreSourceSubalgebra d n r)

def segreCoordinate {d : ℕ} {n : Fin d → ℕ} {r : ℕ}
    (iq : Fin r × TensorIndex d n) : SegreSource d n r :=
  ⟨segreCoordinatePolynomial iq, Algebra.subset_adjoin (Set.mem_range_self iq)⟩

/-- Extract the ordered tuple of actual tensor coordinates of a character. -/
def characterTuple {d : ℕ} {n : Fin d → ℕ} {r : ℕ}
    (f : SegreSource d n r →ₐ[ℂ] ℂ) : Fin r → Tensor ℂ d n :=
  fun i => WithLp.toLp 2 (fun q => f (segreCoordinate (i, q)))

/-- Pullback of ambient tensor coordinates by actual summand addition. -/
def additionAlgebraHom (d : ℕ) (n : Fin d → ℕ) (r : ℕ) :
    MvPolynomial (TensorIndex d n) ℂ →ₐ[ℂ] SegreSource d n r :=
  MvPolynomial.aeval (fun q => ∑ i : Fin r, segreCoordinate (i, q))

def SegreAlgebraStructureStatement : Prop :=
  ∀ (d : ℕ) (n : Fin d → ℕ) (r : ℕ),
    IsDomain (SegreSource d n r) ∧ Algebra.FiniteType ℂ (SegreSource d n r)

/-- Exact point correspondence; no scheme-fiber or analytic theorem is built
into the statement. It includes every zero summand and all finite ranks. -/
def SegreCharactersStatement : Prop :=
  ∀ (d : ℕ) (n : Fin d → ℕ) (r : ℕ), 0 < d →
    Function.Injective (characterTuple (d := d) (n := n) (r := r)) ∧
    Set.range (characterTuple (d := d) (n := n) (r := r)) = closedRankOneProduct ℂ d n r ∧
    ∀ f : SegreSource d n r →ₐ[ℂ] ℂ,
      f.comp (additionAlgebraHom d n r) =
        MvPolynomial.aeval (fun q => (∑ i, characterTuple f i) q)



end NLA.TR06.Proposed

end
end

-- NLA.TR06.ClosedCone
section
/-
Copyright (c) 2026 George Stepaniants. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: George Stepaniants

Department of Computing and Mathematical Sciences, California Institute of
Technology. Original TR-06 mathematical proof: Matthew J. Colbrook.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Set
namespace NLA.TR06

variable {𝕜 : Type*} [RCLike 𝕜] {d : ℕ} {n : Fin d → ℕ}

/-- A genuine homogeneous polynomial expression of degree at most d for positive d. The whole
finite family ranges over all tensor pivot/target coordinate pairs. -/
def rankOnePivotPolynomial (𝕜 : Type*) [RCLike 𝕜] {d : ℕ} {n : Fin d → ℕ}
    (p q : TensorIndex d n) : MvPolynomial (TensorIndex d n) 𝕜 :=
  MvPolynomial.X q * MvPolynomial.X p ^ (d - 1) -
    ∏ j : Fin d, MvPolynomial.X (Function.update p j (q j))

/-- Finite diagonal product identity in an arbitrary commutative monoid.
It uses no cancellation and therefore applies inside raw factor polynomial rings. -/
theorem prod_prod_diagonal_identity {M ι : Type*} [CommMonoid M] [Fintype ι] [DecidableEq ι]
    (a b : ι → M) :
    (∏ i, a i) * (∏ i, b i) ^ (Fintype.card ι - 1) =
      ∏ j, ∏ i, if i = j then a i else b i := by
  classical
  rw [Finset.prod_comm]
  symm
  calc
    (∏ i, ∏ j, if i = j then a i else b i) =
        ∏ i, a i * b i ^ (Fintype.card ι - 1) := by
      apply Finset.prod_congr rfl
      intro i _
      rw [Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (Finset.mem_univ i)]
      simp only [if_true]
      congr 1
      calc
        (∏ j ∈ Finset.univ \ {i}, if i = j then a i else b i) =
            ∏ _j ∈ (Finset.univ \ {i} : Finset ι), b i := by
          apply Finset.prod_congr rfl
          intro j hj
          have hne : i ≠ j := by
            intro h
            exact (Finset.mem_sdiff.mp hj).2 (by simp [← h])
          simp [hne]
        _ = b i ^ (Fintype.card ι - 1) := by
          simp [Finset.card_sdiff]
    _ = (∏ i, a i) * (∏ i, b i) ^ (Fintype.card ι - 1) := by
      rw [Finset.prod_mul_distrib, Finset.prod_pow]

/-- Every pivot equation holds for every pure tensor, even at a zero pivot. -/
theorem pureTensor_pivot_identity (_hd : 0 < d)
    (u : (j : Fin d) → Fin (n j) → 𝕜) (p q : TensorIndex d n) :
    pureTensor u q * pureTensor u p ^ (d - 1) =
      ∏ j : Fin d, pureTensor u (Function.update p j (q j)) := by
  change (∏ i, u i (q i)) * (∏ i, u i (p i)) ^ (d - 1) =
    ∏ j, ∏ i, u i ((Function.update p j (q j)) i)
  have hprod := prod_prod_diagonal_identity (fun i : Fin d => u i (q i))
    (fun i : Fin d => u i (p i))
  simp only [Fintype.card_fin] at hprod
  rw [hprod]
  apply Finset.prod_congr rfl
  intro j _
  apply Finset.prod_congr rfl
  intro i _
  by_cases h : i = j
  · subst i
    simp
  · simp [h]

/-- Normalized coordinate slices of an actual tensor at a fixed pivot. -/
def rankOneNormalizedFactors (p : TensorIndex d n) (A : Tensor 𝕜 d n)
    (j : Fin d) (i : Fin (n j)) : 𝕜 := A (Function.update p j i) / A p

/-- The pivot identities reconstruct the original tensor whenever the chosen
pivot is actually nonzero; only this converse step uses division. -/
theorem reconstruction_of_pivot_equations (hd : 0 < d) (A : Tensor 𝕜 d n)
    (p : TensorIndex d n) (hp : A p ≠ 0)
    (heq : ∀ q : TensorIndex d n,
      A q * A p ^ (d - 1) = ∏ j : Fin d, A (Function.update p j (q j))) :
    A = A p • pureTensor (rankOneNormalizedFactors p A) := by
  ext q
  change A q = A p * ∏ j, A (Function.update p j (q j)) / A p
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← heq q]
  have hpow : A p ^ d = A p ^ (d - 1) * A p := by
    rw [← pow_succ]
    congr 1
    omega
  rw [hpow]
  field_simp

private theorem pureTensor_absorb_scale
    (u : (j : Fin d) → Fin (n j) → 𝕜) (j₀ : Fin d) (t : 𝕜) :
    pureTensor (Function.update u j₀ (t • u j₀)) = t • pureTensor u := by
  ext q
  change (∏ j, Function.update u j₀ (t • u j₀) j (q j)) = t * ∏ j, u j (q j)
  calc
    (∏ j, Function.update u j₀ (t • u j₀) j (q j)) =
        ∏ j, (if j = j₀ then t else 1) * u j (q j) := by
      apply Finset.prod_congr rfl
      intro j _
      by_cases h : j = j₀
      · subst j
        simp
      · simp [h]
    _ = t * ∏ j, u j (q j) := by rw [Finset.prod_mul_distrib]; simp

/-- Zero or actual nonzero rank one is equivalent to every pivot equation. -/
theorem rankAtMostOne_iff_pivot_equations (hd : 0 < d) (A : Tensor 𝕜 d n) :
    rankAtMostOne A ↔ ∀ p q : TensorIndex d n,
      A q * A p ^ (d - 1) = ∏ j : Fin d, A (Function.update p j (q j)) := by
  constructor
  · rintro (rfl | ⟨_, u, rfl⟩) p q
    · simp [hd.ne']
    · exact pureTensor_pivot_identity hd u p q
  · intro h
    by_cases hA : A = 0
    · exact Or.inl hA
    · have hex : ∃ p : TensorIndex d n, A p ≠ 0 := by
        by_contra hn
        push Not at hn
        apply hA
        ext q
        exact hn q
      obtain ⟨p, hp⟩ := hex
      let j₀ : Fin d := ⟨0, hd⟩
      refine Or.inr ⟨hA, Function.update (rankOneNormalizedFactors p A) j₀
        (A p • rankOneNormalizedFactors p A j₀), ?_⟩
      exact (pureTensor_absorb_scale _ j₀ (A p)).trans
        (reconstruction_of_pivot_equations hd A p hp (h p)).symm

/-- The actual closed cone is the common zero locus of a genuine finite
family of coordinate polynomials. No assertion about their generated ideal is made. -/
theorem rankAtMostOne_iff_eval_pivotPolynomial_eq_zero (hd : 0 < d) (A : Tensor 𝕜 d n) :
    rankAtMostOne A ↔ ∀ p q : TensorIndex d n,
      MvPolynomial.eval (fun v => A v) (rankOnePivotPolynomial 𝕜 p q) = 0 := by
  rw [rankAtMostOne_iff_pivot_equations hd A]
  simp [rankOnePivotPolynomial, MvPolynomial.eval_mul, MvPolynomial.eval_pow,
    sub_eq_zero]

/-- Exact generic-scalar pivot reconstruction from actual rank-one status. -/
theorem rankOne_reconstruction_rlike (hd : 0 < d) (A : Tensor 𝕜 d n)
    (hA : RankOne A) (p : TensorIndex d n) (hp : A p ≠ 0) :
    A = A p • pureTensor (rankOneNormalizedFactors p A) :=
  reconstruction_of_pivot_equations hd A p hp
    ((rankAtMostOne_iff_pivot_equations hd A).mp (Or.inr hA) p)

/-- The raw factor parametrization has exactly the zero-inclusive cone as range. -/
theorem range_pureTensor_eq_rankAtMostOne (hd : 0 < d) :
    Set.range (pureTensor : ((j : Fin d) → Fin (n j) → 𝕜) → Tensor 𝕜 d n) =
      {A : Tensor 𝕜 d n | rankAtMostOne A} := by
  ext A
  constructor
  · rintro ⟨u, rfl⟩
    by_cases h : pureTensor u = 0
    · exact Or.inl h
    · exact Or.inr ⟨h, u, rfl⟩
  · rintro (rfl | ⟨_, u, hu⟩)
    · refine ⟨fun _ _ => 0, ?_⟩
      ext q
      simp [pureTensor, hd.ne']
    · exact ⟨u, hu⟩

/-- Closedness of the actual cone follows from the proved polynomial zero locus. -/
theorem isClosed_rankAtMostOne (hd : 0 < d) :
    IsClosed {A : Tensor 𝕜 d n | rankAtMostOne A} := by
  have heq : {A : Tensor 𝕜 d n | rankAtMostOne A} =
      ⋂ p, ⋂ q, {A | MvPolynomial.eval (fun v => A v) (rankOnePivotPolynomial 𝕜 p q) = 0} := by
    ext A
    simp only [mem_iInter, mem_ofPred_eq]
    exact rankAtMostOne_iff_eval_pivotPolynomial_eq_zero hd A
  rw [heq]
  apply isClosed_iInter
  intro p
  apply isClosed_iInter
  intro q
  exact isClosed_eq ((MvPolynomial.continuous_eval _).comp (PiLp.continuous_ofLp 2 _))
    continuous_const

/-- Closedness of the full tensor product, including zero entries and r=0. -/
theorem isClosed_closedRankOneProduct (hd : 0 < d) (r : ℕ) :
    IsClosed (closedRankOneProduct 𝕜 d n r) := by
  change IsClosed {a : Fin r → Tensor 𝕜 d n | ∀ i, rankAtMostOne (a i)}
  simp only [ofPred_forall]
  apply isClosed_iInter
  intro i
  change IsClosed ((fun a : Fin r → Tensor 𝕜 d n => a i) ⁻¹'
    {A : Tensor 𝕜 d n | rankAtMostOne A})
  exact (isClosed_rankAtMostOne (𝕜 := 𝕜) (n := n) hd).preimage
    (continuous_apply i : Continuous (fun a : Fin r → Tensor 𝕜 d n => a i))

/-- Closedness of the entire addition fiber, without rank or uniqueness premises. -/
theorem isClosed_closedAdditionFiber (hd : 0 < d) (r : ℕ) (A : Tensor 𝕜 d n) :
    IsClosed (closedAdditionFiber r A) := by
  change IsClosed (closedRankOneProduct 𝕜 d n r ∩ {a | ∑ i, a i = A})
  exact (isClosed_closedRankOneProduct hd r).inter
    (isClosed_eq (continuous_finsetSum _ (fun i _ => continuous_apply i)) continuous_const)

end NLA.TR06

end
end

-- NLA.TR06.SegreAlgebra
section
/-
Copyright (c) 2026 George Stepaniants. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: George Stepaniants

Department of Computing and Mathematical Sciences, California Institute of
Technology. Original TR-06 mathematical proof: Matthew J. Colbrook.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Set
namespace NLA.TR06.Proposed

variable {d : ℕ} {n : Fin d → ℕ} {r : ℕ}

theorem segre_algebra_structure : SegreAlgebraStructureStatement := by
  intro d n r
  constructor
  · infer_instance
  · exact Algebra.FiniteType.adjoin_of_finite (Set.finite_range _)

/-- Every character is determined by its actual ordered tensor coordinates. -/
theorem characterTuple_injective :
    Function.Injective (characterTuple (d := d) (n := n) (r := r)) := by
  intro f g hfg
  apply AlgHom.adjoin_ext
  rintro p ⟨⟨i, q⟩, rfl⟩
  exact congrArg (fun a : Fin r → Tensor ℂ d n => a i q) hfg

/-- Character extraction commutes exactly with actual tensor addition. -/
theorem character_comp_addition (f : SegreSource d n r →ₐ[ℂ] ℂ) :
    f.comp (additionAlgebraHom d n r) =
      MvPolynomial.aeval (fun q => (∑ i, characterTuple f i) q) := by
  ext q
  simp [additionAlgebraHom, characterTuple]

/-- Restricting a raw-factor evaluation gives an actual source character. -/
def factorCharacter (u : Fin r → (j : Fin d) → Fin (n j) → ℂ) :
    SegreSource d n r →ₐ[ℂ] ℂ :=
  (MvPolynomial.aeval (fun x : OrderedFactorIndex d n r => u x.1 x.2.1 x.2.2)).comp
    (segreSourceSubalgebra d n r).val

theorem characterTuple_factorCharacter
    (u : Fin r → (j : Fin d) → Fin (n j) → ℂ) :
    characterTuple (factorCharacter u) = fun i => pureTensor (u i) := by
  funext i
  ext q
  simp [characterTuple, factorCharacter, segreCoordinate, segreCoordinatePolynomial, pureTensor]

/-- Genuine polynomial relations inside the source subalgebra; no assertion
about the ideal generated by these relations is used. -/
theorem segreCoordinate_pivot_identity (i : Fin r) (p q : TensorIndex d n) :
    segreCoordinate (i, q) * segreCoordinate (i, p) ^ (d - 1) =
      ∏ j : Fin d, segreCoordinate (i, Function.update p j (q j)) := by
  apply Subtype.ext
  change (segreSourceSubalgebra d n r).val
      (segreCoordinate (i, q) * segreCoordinate (i, p) ^ (d - 1)) =
    (segreSourceSubalgebra d n r).val
      (∏ j : Fin d, segreCoordinate (i, Function.update p j (q j)))
  rw [map_mul, map_pow, map_prod]
  change segreCoordinatePolynomial (i, q) * segreCoordinatePolynomial (i, p) ^ (d - 1) =
    ∏ j : Fin d, segreCoordinatePolynomial (i, Function.update p j (q j))
  unfold segreCoordinatePolynomial
  have h := prod_prod_diagonal_identity
    (fun j : Fin d => (MvPolynomial.X (i, ⟨j, q j⟩) : MvPolynomial (OrderedFactorIndex d n r) ℂ))
    (fun j : Fin d => (MvPolynomial.X (i, ⟨j, p j⟩) : MvPolynomial (OrderedFactorIndex d n r) ℂ))
  simp only [Fintype.card_fin] at h
  rw [h]
  apply Finset.prod_congr rfl
  intro j _
  apply Finset.prod_congr rfl
  intro k _
  by_cases hkj : k = j
  · subst k
    simp
  · simp [hkj]

/-- Every source character yields actual zero-or-rank-one tensor summands. -/
theorem characterTuple_mem_closedProduct (hd : 0 < d)
    (f : SegreSource d n r →ₐ[ℂ] ℂ) :
    characterTuple f ∈ closedRankOneProduct ℂ d n r := by
  intro i
  apply (rankAtMostOne_iff_pivot_equations hd (characterTuple f i)).mpr
  intro p q
  change f (segreCoordinate (i, q)) * f (segreCoordinate (i, p)) ^ (d - 1) =
    ∏ j : Fin d, f (segreCoordinate (i, Function.update p j (q j)))
  simpa only [map_mul, map_pow, map_prod] using
    congrArg f (segreCoordinate_pivot_identity i p q)

/-- Every actual full closed-product tuple is realized by a source character. -/
theorem range_characterTuple (hd : 0 < d) :
    Set.range (characterTuple (d := d) (n := n) (r := r)) =
      closedRankOneProduct ℂ d n r := by
  ext a
  constructor
  · rintro ⟨f, rfl⟩
    exact characterTuple_mem_closedProduct hd f
  · intro ha
    have hfactor (i : Fin r) : ∃ u : (j : Fin d) → Fin (n j) → ℂ, pureTensor u = a i := by
      change a i ∈ Set.range (pureTensor : ((j : Fin d) → Fin (n j) → ℂ) → Tensor ℂ d n)
      rw [range_pureTensor_eq_rankAtMostOne hd]
      exact ha i
    choose u hu using hfactor
    refine ⟨factorCharacter u, ?_⟩
    rw [characterTuple_factorCharacter]
    exact funext hu

/-- Exact character/actual-tuple correspondence, with addition compatibility. -/
theorem segre_characters : SegreCharactersStatement := by
  intro d n r hd
  exact ⟨characterTuple_injective, range_characterTuple hd, character_comp_addition⟩

end NLA.TR06.Proposed

end
end

-- NLA.Proofs.TR06.UnramifiedDifferentialAlgebra
section
/-
Copyright (c) 2026. Released under Apache 2.0 license.
The actual square-zero uniqueness argument for a localized point derivation.
-/

set_option autoImplicit false
noncomputable section
open Function
namespace NLA.Proofs.TR06.UnramifiedDifferential

/-- A point derivation vanishing on the base vanishes at an unramified point.
The denominator is required to have a genuinely nonzero value at the character;
no Jacobian certificate or differential injectivity is assumed. -/
theorem point_derivation_zero_of_unramified_away
    {R S Sr : Type*} [CommRing R] [CommRing S] [CommRing Sr]
    [Algebra R S] [Algebra R Sr] [Algebra S Sr] [IsScalarTower R S Sr]
    (r : R) [IsLocalization.Away (algebraMap R S r) Sr]
    [Algebra.FormallyUnramified R Sr]
    (χ : S →+* ℂ) (hden : χ (algebraMap R S r) ≠ 0)
    (δ : S →+ ℂ)
    (hmul : ∀ a b, δ (a*b) = χ a * δ b + χ b * δ a)
    (hbase : ∀ b : R, δ (algebraMap R S b) = 0) :
    ∀ s : S, δ s = 0 := by
  let χR : R →+* ℂ := χ.comp (algebraMap R S)
  let : Algebra R ℂ := χR.toAlgebra
  let f : S →ₐ[R] TrivSqZeroExt ℂ ℂ :=
    { toFun := fun s => ⟨χ s, δ s⟩
      map_zero' := by ext <;> simp
      map_one' := by
        ext
        · exact χ.map_one
        · simpa using hbase (1 : R)
      map_add' := by
        intro a b
        apply TrivSqZeroExt.ext
        · change χ (a+b) = χ a + χ b; exact χ.map_add a b
        · change δ (a+b) = δ a + δ b; exact δ.map_add a b
      map_mul' := by
        intro a b
        ext
        · exact χ.map_mul a b
        · change δ (a*b) = χ a * δ b + δ a * χ b
          rw [hmul, mul_comm (δ a) (χ b)]
      commutes' := by
        intro b
        ext
        · rfl
        · exact hbase b }
  let χA : S →ₐ[R] ℂ := { χ with commutes' := fun _ => rfl }
  let f0 : S →ₐ[R] TrivSqZeroExt ℂ ℂ := (TrivSqZeroExt.inlAlgHom R ℂ ℂ).comp χA
  have hf : IsUnit (f (algebraMap R S r)) := by
    rw [TrivSqZeroExt.isUnit_iff_isUnit_fst]
    exact isUnit_iff_ne_zero.mpr hden
  have hf0 : IsUnit (f0 (algebraMap R S r)) := by
    rw [TrivSqZeroExt.isUnit_iff_isUnit_fst]
    exact isUnit_iff_ne_zero.mpr hden
  let F : Sr →ₐ[R] TrivSqZeroExt ℂ ℂ := IsLocalization.Away.liftAlgHom (algebraMap R S r) hf
  let F0 : Sr →ₐ[R] TrivSqZeroExt ℂ ℂ := IsLocalization.Away.liftAlgHom (algebraMap R S r) hf0
  have hF (s : S) : F (algebraMap S Sr s) = f s :=
    IsLocalization.Away.lift_eq (algebraMap R S r) hf s
  have hF0 (s : S) : F0 (algebraMap S Sr s) = f0 s :=
    IsLocalization.Away.lift_eq (algebraMap R S r) hf0 s
  have hcomp : (TrivSqZeroExt.fstHom R ℂ ℂ).comp F =
      (TrivSqZeroExt.fstHom R ℂ ℂ).comp F0 := by
    apply AlgHom.coe_ringHom_injective
    apply IsLocalization.ringHom_ext (Submonoid.powers (algebraMap R S r))
    ext s
    change (F (algebraMap S Sr s)).fst = (F0 (algebraMap S Sr s)).fst
    rw [hF, hF0]
    rfl
  have heq : F = F0 := Algebra.FormallyUnramified.lift_unique_of_ringHom
    (TrivSqZeroExt.fstHom R ℂ ℂ).toRingHom
    ⟨2, TrivSqZeroExt.kerIdeal_sq ℂ ℂ⟩ F F0
    (by exact congrArg AlgHom.toRingHom hcomp)
  intro s
  have hs := congrArg (fun g : Sr →ₐ[R] TrivSqZeroExt ℂ ℂ => (g (algebraMap S Sr s)).snd) heq
  rw [hF, hF0] at hs
  exact hs

/-- The preceding result for the canonical simultaneously localized source
and base used by the retained generic-unramified theorem. -/
theorem point_derivation_zero_of_localized_unramified
    {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (r : R)
    (hunram : Algebra.FormallyUnramified (Localization.Away r)
      (Localization (Algebra.algebraMapSubmonoid S (Submonoid.powers r))))
    (χ : S →+* ℂ) (hden : χ (algebraMap R S r) ≠ 0)
    (δ : S →+ ℂ)
    (hmul : ∀ a b, δ (a*b) = χ a * δ b + χ b * δ a)
    (hbase : ∀ b : R, δ (algebraMap R S b) = 0) :
    ∀ s : S, δ s = 0 := by
  let Sr := Localization (Algebra.algebraMapSubmonoid S (Submonoid.powers r))
  let : IsLocalization.Away (algebraMap R S r) Sr := by
    simpa only [Algebra.algebraMapSubmonoid_powers] using
      (inferInstance : IsLocalization (Algebra.algebraMapSubmonoid S (Submonoid.powers r)) Sr)
  let : Algebra.FormallyUnramified (Localization.Away r) Sr := hunram
  let : Algebra.FormallyUnramified R (Localization.Away r) :=
    Algebra.FormallyUnramified.of_isLocalization (Submonoid.powers r)
  let : Algebra.FormallyUnramified R Sr :=
    Algebra.FormallyUnramified.comp R (Localization.Away r) Sr
  exact point_derivation_zero_of_unramified_away (Sr := Sr) r χ hden δ hmul hbase

end NLA.Proofs.TR06.UnramifiedDifferential

end
end

-- NLA.Proofs.TR06.UnramifiedDifferentialCoordinates
section
/-
Copyright (c) 2026. Released under Apache 2.0 license.
Actual polynomial pullback from the ordered Segre source to pivot parameters.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NLA.TR06 NLA.TR06.Segre NLA.TR06.Proposed
namespace NLA.Proofs.TR06.UnramifiedDifferential

variable {d : ℕ} {n : Fin d → ℕ} {r : ℕ}

/-- Raw factor entries with the amplitude absorbed in one fixed actual mode. -/
def rawPivotPolynomial (q₀ : Fin r → TensorIndex d n) (j₀ : Fin d)
    (c : OrderedFactorIndex d n r) : MvPolynomial (Coordinate q₀) ℂ :=
  (if c.2.1 = j₀ then MvPolynomial.X ⟨c.1, none⟩ else 1) *
    factorPolynomial ℂ q₀ c.1 c.2.1 c.2.2

/-- Restriction of actual raw-factor polynomial substitution to SegreSource. -/
def pivotSourceHom (q₀ : Fin r → TensorIndex d n) (j₀ : Fin d) :
    SegreSource d n r →ₐ[ℂ] MvPolynomial (Coordinate q₀) ℂ :=
  (MvPolynomial.aeval (R := ℂ) (rawPivotPolynomial q₀ j₀)).comp
    (segreSourceSubalgebra d n r).val

@[simp] theorem pivotSourceHom_coordinate (q₀ : Fin r → TensorIndex d n)
    (j₀ : Fin d) (i : Fin r) (q : TensorIndex d n) :
    pivotSourceHom q₀ j₀ (segreCoordinate (i,q)) = summandPolynomial ℂ q₀ i q := by
  change (MvPolynomial.aeval (R := ℂ) (rawPivotPolynomial q₀ j₀))
      (∏ j : Fin d, MvPolynomial.X (i, ⟨j, q j⟩)) = _
  rw [map_prod]
  have hv (j : Fin d) :
      (MvPolynomial.aeval (R := ℂ) (rawPivotPolynomial q₀ j₀)) (MvPolynomial.X (i, ⟨j,q j⟩)) =
        (if j = j₀ then MvPolynomial.X ⟨i,none⟩ else 1) *
          factorPolynomial ℂ q₀ i j (q j) := MvPolynomial.aeval_X (R := ℂ) _ _
  simp_rw [hv]
  rw [Finset.prod_mul_distrib]
  simp [summandPolynomial]

@[simp] theorem pivotSourceHom_addition (q₀ : Fin r → TensorIndex d n)
    (j₀ : Fin d) (q : TensorIndex d n) :
    pivotSourceHom q₀ j₀ (additionAlgebraHom d n r (MvPolynomial.X q)) =
      sumPolynomial ℂ q₀ q := by
  simp [additionAlgebraHom, sumPolynomial]

/-- The genuine dual-number first jet at a parameter point and direction. -/
def pivotJet {q₀ : Fin r → TensorIndex d n} (z v : Parameter ℂ q₀) :
    MvPolynomial (Coordinate q₀) ℂ →ₐ[ℂ] TrivSqZeroExt ℂ ℂ :=
  MvPolynomial.aeval (R := ℂ) (fun c => ((z c, v c) : TrivSqZeroExt ℂ ℂ))

@[simp] theorem pivotJet_X {q₀ : Fin r → TensorIndex d n}
    (z v : Parameter ℂ q₀) (c : Coordinate q₀) :
    pivotJet z v (MvPolynomial.X c) = (z c, v c) := by
  exact MvPolynomial.aeval_X (R := ℂ) _ _

@[simp] theorem pivotJet_fst {q₀ : Fin r → TensorIndex d n}
    (z v : Parameter ℂ q₀) (p : MvPolynomial (Coordinate q₀) ℂ) :
    (pivotJet z v p).fst = MvPolynomial.eval (fun c => z c) p := by
  have h : (TrivSqZeroExt.fstHom ℂ ℂ ℂ).comp (pivotJet z v) =
      MvPolynomial.aeval (R := ℂ) (fun c => z c) := by
    ext c
    change (pivotJet z v (MvPolynomial.X c)).fst =
      (MvPolynomial.aeval (R := ℂ) (fun c => z c)) (MvPolynomial.X c)
    rw [pivotJet_X, MvPolynomial.aeval_X]
    rfl
  exact AlgHom.congr_fun h p

@[simp] theorem pivotJet_C {q₀ : Fin r → TensorIndex d n}
    (z v : Parameter ℂ q₀) (c : ℂ) :
    pivotJet z v (MvPolynomial.C c) = TrivSqZeroExt.inl c := by
  exact MvPolynomial.aeval_C _ _

@[simp] theorem pivotJet_add_snd {q₀ : Fin r → TensorIndex d n}
    (z v : Parameter ℂ q₀) (p q : MvPolynomial (Coordinate q₀) ℂ) :
    (pivotJet z v (p+q)).snd = (pivotJet z v p).snd + (pivotJet z v q).snd := by
  rw [map_add]
  rfl

theorem pivotJet_mul_snd {q₀ : Fin r → TensorIndex d n}
    (z v : Parameter ℂ q₀) (p q : MvPolynomial (Coordinate q₀) ℂ) :
    (pivotJet z v (p*q)).snd =
      MvPolynomial.eval (fun c => z c) p * (pivotJet z v q).snd +
      (pivotJet z v p).snd * MvPolynomial.eval (fun c => z c) q := by
  rw [map_mul]
  change (pivotJet z v p).fst * (pivotJet z v q).snd +
    (pivotJet z v p).snd * (pivotJet z v q).fst = _
  rw [pivotJet_fst, pivotJet_fst]

/-- The amplitude is exactly one of the actual summand coordinate functions. -/
@[simp] theorem summandPolynomial_pivot (q₀ : Fin r → TensorIndex d n) (i : Fin r) :
    summandPolynomial ℂ q₀ i (q₀ i) = MvPolynomial.X ⟨i, none⟩ := by
  simp [summandPolynomial, factorPolynomial]

/-- A one-mode replacement gives amplitude times the corresponding actual
non-anchor parameter coordinate. -/
theorem summandPolynomial_update (q₀ : Fin r → TensorIndex d n) (i : Fin r)
    (j : Fin d) (u : {u : Fin (n j) // u ≠ q₀ i j}) :
    summandPolynomial ℂ q₀ i (Function.update (q₀ i) j u.val) =
      MvPolynomial.X ⟨i, none⟩ * MvPolynomial.X ⟨i, some ⟨j,u⟩⟩ := by
  unfold summandPolynomial
  congr 1
  rw [Finset.prod_eq_single j]
  · simp [factorPolynomial, u.property]
  · intro b _hb hbj
    simp [Function.update_of_ne hbj, factorPolynomial]
  · simp

/-- Vanishing of every actual Segre coordinate jet forces the literal pivot
parameter direction to vanish whenever all amplitudes are nonzero. -/
theorem pivotJet_direction_zero (q₀ : Fin r → TensorIndex d n)
    (z v : Parameter ℂ q₀) (hz : ∀ i, z ⟨i,none⟩ ≠ 0)
    (hzero : ∀ i q, (pivotJet z v (summandPolynomial ℂ q₀ i q)).snd = 0) : v = 0 := by
  have ha (i : Fin r) : v ⟨i,none⟩ = 0 := by
    simpa using hzero i (q₀ i)
  ext c
  rcases c with ⟨i, _ | ⟨j,u⟩⟩
  · exact ha i
  · have h := hzero i (Function.update (q₀ i) j u.val)
    rw [summandPolynomial_update, map_mul, pivotJet_X, pivotJet_X] at h
    change z ⟨i,none⟩ * v ⟨i,some ⟨j,u⟩⟩ + v ⟨i,none⟩ * z ⟨i,some ⟨j,u⟩⟩ = 0 at h
    rw [ha, zero_mul, add_zero] at h
    exact (mul_eq_zero.mp h).resolve_left (hz i)

end NLA.Proofs.TR06.UnramifiedDifferential

end
end

-- NLA.Proofs.TR06.UnramifiedDifferentialJet
section
/-
Copyright (c) 2026. Released under Apache 2.0 license.
The actual algebraic jet equals the directional analytic derivative.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped BigOperators
open NLA.TR06 NLA.TR06.Segre
namespace NLA.Proofs.TR06.UnramifiedDifferential

variable {d : ℕ} {n : Fin d → ℕ} {r : ℕ} {q₀ : Fin r → TensorIndex d n}

/-- Actual evaluation of every pivot polynomial is a smooth complex map. -/
theorem contDiff_pivot_polynomial (p : MvPolynomial (Coordinate q₀) ℂ)
    (k : WithTop ℕ∞) :
    ContDiff ℂ k (fun z : Parameter ℂ q₀ => MvPolynomial.eval (fun c => z c) p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simpa only [MvPolynomial.eval_C] using (contDiff_const : ContDiff ℂ k (fun _ : Parameter ℂ q₀ => c))
  | add p q hp hq => simpa only [MvPolynomial.eval_add] using hp.add hq
  | mul_X p c hp =>
    simpa only [MvPolynomial.eval_mul, MvPolynomial.eval_X] using
      hp.mul (contDiff_piLp_apply (p := 2) (i := c))

/-- The genuine first jet gives the derivative along the actual affine line. -/
theorem hasDerivAt_pivot_polynomial_line
    (p : MvPolynomial (Coordinate q₀) ℂ) (z v : Parameter ℂ q₀) :
    HasDerivAt (fun t : ℂ => MvPolynomial.eval (fun c => (z + t • v) c) p)
      (pivotJet z v p).snd 0 := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    simpa only [MvPolynomial.eval_C, pivotJet_C, TrivSqZeroExt.snd_inl] using
        (hasDerivAt_const (0 : ℂ) c)
  | add p q hp hq =>
    convert hp.add hq using 1 <;> try rfl
    · funext t
      simp only [MvPolynomial.eval_add, Pi.add_apply]
    · exact pivotJet_add_snd z v p q
  | mul_X p c hp =>
    have hc : HasDerivAt (fun t : ℂ => z c + t * v c) (v c) 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).mul_const (v c)).const_add (z c)
    have h := hp.mul hc
    convert h using 1 <;> try rfl
    · ext t
      simp only [MvPolynomial.eval_mul, MvPolynomial.eval_X, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul, Pi.mul_apply]
    · rw [pivotJet_mul_snd, pivotJet_X]
      simp only [TrivSqZeroExt.snd_mk, MvPolynomial.eval_X, zero_mul, add_zero,
        zero_smul]
      ring

/-- The actual tensor-valued addition map is differentiable everywhere. -/
theorem differentiable_pivot_sum (q₀ : Fin r → TensorIndex d n) :
    Differentiable ℂ (sum (𝕜 := ℂ) q₀) := by
  apply (differentiable_piLp (p := 2)).mpr
  intro q
  have hp := (contDiff_pivot_polynomial (sumPolynomial ℂ q₀ q) 1).differentiable one_ne_zero
  simpa only [eval_sumPolynomial] using hp

/-- A vector killed by the actual Fréchet addition derivative gives a zero
jet on each actual addition coordinate polynomial. -/
theorem pivotJet_sum_zero_of_fderiv_eq_zero (q₀ : Fin r → TensorIndex d n)
    (z v : Parameter ℂ q₀) (hv : fderiv ℂ (sum q₀) z v = 0) :
    ∀ q, (pivotJet z v (sumPolynomial ℂ q₀ q)).snd = 0 := by
  have hl : HasDerivAt (fun t : ℂ => z + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add z
  have hf : HasFDerivAt (sum q₀) (fderiv ℂ (sum q₀) z) (z + (0 : ℂ) • v) := by
    simpa using (differentiable_pivot_sum q₀ z).hasFDerivAt
  have hs := hf.comp_hasDerivAt 0 hl
  simp only [hv] at hs
  intro q
  have hq := (PiLp.proj (𝕜 := ℂ) (p := 2) (β := fun _ : TensorIndex d n => ℂ) q).hasFDerivAt.comp_hasDerivAt 0 hs
  have hp := hasDerivAt_pivot_polynomial_line (sumPolynomial ℂ q₀ q) z v
  simp only [eval_sumPolynomial] at hp
  have he := hp.unique hq
  simpa using he

end NLA.Proofs.TR06.UnramifiedDifferential

end
end

-- NLA.TR06.GenericFiniteLocalizationDefinitions
section
/-
Proposed generic finite-localization statement, before implementation or approval.
No theorem asserting this proposition is declared here.
Formalization: George Stepaniants, Department of Computing and Mathematical
Sciences, California Institute of Technology.
-/

set_option autoImplicit false
noncomputable section
open Function
universe u v

namespace NLA.TR06.Proposed

/-- A dominant finite-type map of affine integral schemes that is quasi-finite
at the source generic point becomes finite after a nonzero target localization.
The displayed source localization inverts the image of the powers of r; its
canonical scalar action is that of R[1/r], not that of R alone. -/
def GenericFiniteLocalizationStatement : Prop :=
  ∀ (R : Type u) (S : Type v) [CommRing R] [CommRing S] [IsDomain R] [IsDomain S]
    [Algebra R S] [Algebra.FiniteType R S],
    Injective (algebraMap R S) →
    Algebra.QuasiFiniteAt R (⊥ : Ideal S) →
    ∃ r : R, r ≠ 0 ∧
      Module.Finite (Localization.Away r)
        (Localization (Algebra.algebraMapSubmonoid S (Submonoid.powers r)))



end NLA.TR06.Proposed

end
end

-- NLA.TR06.GenericFiniteLocalization
section
/-
Copyright (c) 2026 George Stepaniants. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: George Stepaniants
Department of Computing and Mathematical Sciences, California Institute of Technology.

The exact intermediate statement was independently reviewed before implementation.
Generic-point quasi-finiteness is a premise, not a conclusion about tensor fibers.
-/

set_option autoImplicit false
noncomputable section
open Function

namespace NLA.TR06.Proposed

/-- Quasi-finiteness at the generic point becomes finiteness after inverting a
nonzero element of the base domain, using the canonical localized scalar action. -/
theorem generic_finite_localization : GenericFiniteLocalizationStatement := by
  classical
  intro R S _ _ _ _ _ _ _hinj hqf
  let : Algebra.QuasiFiniteAt R (⊥ : Ideal S) := hqf
  obtain ⟨A, hA, t, ht, hbij⟩ :=
    Algebra.QuasiFiniteAt.exists_fg_and_exists_notMem_and_awayMap_bijective (R := R) (⊥ : Ideal S)
  let : Module.Finite R A := ⟨(Submodule.fg_top A.toSubmodule).mpr hA⟩
  have ht0 : t ≠ 0 := by simpa using ht
  obtain ⟨r, hr, hdiv⟩ := (IsIntegral.of_finite R t).isAlgebraic.exists_nonzero_dvd
    (mem_nonZeroDivisors_of_ne_zero ht0)
  have hsurj := (Localization.awayMap_bijective_of_dvd A.val.toRingHom hdiv hbij).surjective
  refine ⟨r, hr, ?_⟩
  let Rr := Localization.Away r
  let Ar := Localization (Algebra.algebraMapSubmonoid A (Submonoid.powers r))
  let Sr := Localization (Algebra.algebraMapSubmonoid S (Submonoid.powers r))
  let : Module.Finite Rr Ar := Module.Finite.of_isLocalization R A (Submonoid.powers r)
  let : IsLocalization.Away (algebraMap R A r) Ar := by
    simpa only [Algebra.algebraMapSubmonoid_powers] using
      (inferInstance : IsLocalization (Algebra.algebraMapSubmonoid A (Submonoid.powers r)) Ar)
  let : IsLocalization.Away (A.val.toRingHom (algebraMap R A r)) Sr := by
    have hval : A.val.toRingHom (algebraMap R A r) = algebraMap R S r := A.val.commutes r
    rw [hval]
    simpa only [Algebra.algebraMapSubmonoid_powers] using
      (inferInstance : IsLocalization (Algebra.algebraMapSubmonoid S (Submonoid.powers r)) Sr)
  let f : Ar →ₐ[Rr] Sr := IsLocalization.mapₐ (Submonoid.powers r) Rr Ar Sr A.val
  have hf : f.toRingHom = IsLocalization.Away.map Ar Sr A.val.toRingHom (algebraMap R A r) := by
    apply IsLocalization.ringHom_ext (Algebra.algebraMapSubmonoid A (Submonoid.powers r))
    simp [f, IsLocalization.mapₐ, IsLocalization.Away.map, IsLocalization.map_comp]
  have hfsurj : Surjective f := by
    change Surjective f.toRingHom
    rw [hf, IsLocalization.Away.map_surjective_iff]
    exact Localization.awayMap_surjective_iff.mp hsurj
  exact Module.Finite.of_surjective f.toLinearMap hfsurj


end NLA.TR06.Proposed

end
end

-- NLA.TR06.AdditionLocalizationDefinitions
section

set_option autoImplicit false
noncomputable section
namespace NLA.TR06.Proposed

/-- Actual coordinate algebra of the closure of the addition image, represented
as the image subalgebra inside the integral source coordinate algebra. -/
abbrev AdditionImage (d : ℕ) (n : Fin d → ℕ) (r : ℕ) :=
  ↥(additionAlgebraHom d n r).range

/-- One actual identifiable exact-rank tensor supplies a finite nonempty source
fiber, hence generic quasi-finiteness and a nonzero base finite localization. -/
def AdditionFiniteLocalizationStatement : Prop :=
  ∀ (d : ℕ) (n : Fin d → ℕ) (r : ℕ), 0 < d →
    (∃ A : Tensor ℂ d n, ExactRank r A ∧ Identifiable r A) →
    Algebra.QuasiFiniteAt (AdditionImage d n r) (⊥ : Ideal (SegreSource d n r)) ∧
    ∃ t : AdditionImage d n r, t ≠ 0 ∧
      Module.Finite (Localization.Away t)
        (Localization (Algebra.algebraMapSubmonoid (SegreSource d n r) (Submonoid.powers t)))


end NLA.TR06.Proposed

end
end

-- NLA.TR06.FiniteCharacterFiberDefinitions
section
/-
Proposed exact character-fiber correspondence and quasi-finite bridge.
No proof of these propositions is supplied in this boundary file.
Formalization: George Stepaniants, Department of Computing and Mathematical
Sciences, California Institute of Technology.
-/

set_option autoImplicit false
noncomputable section
universe u v w

namespace NLA.TR06.Proposed

variable {K : Type u} {R : Type v} {S : Type w}
  [CommRing K] [CommRing R] [CommRing S]
  [Algebra K R] [Algebra K S] [Algebra R S] [IsScalarTower K R S]

/-- The ideal in S generated by the kernel of the specified base character. -/
def characterFiberIdeal (χ : R →ₐ[K] K) : Ideal S :=
  (RingHom.ker χ.toRingHom).map (algebraMap R S)

/-- Actual K-valued characters on S lying above one fixed character on R. -/
def characterFiber (χ : R →ₐ[K] K) : Set (S →ₐ[K] K) :=
  {f | f.comp (IsScalarTower.toAlgHom K R S) = χ}

/-- The quotient universal property gives the actual character correspondence,
with the map prescribed as precomposition by the quotient homomorphism. -/
def QuotientCharacterCorrespondenceStatement : Prop :=
  ∀ (K : Type u) (R : Type v) (S : Type w) [CommRing K] [CommRing R] [CommRing S]
    [Algebra K R] [Algebra K S] [Algebra R S] [IsScalarTower K R S]
    (χ : R →ₐ[K] K),
    Set.BijOn
      (fun f : (S ⧸ characterFiberIdeal (S := S) χ) →ₐ[K] K =>
        f.comp (Ideal.Quotient.mkₐ K (characterFiberIdeal (S := S) χ)))
      Set.univ (characterFiber (S := S) χ)

/-- A finite character fiber makes the original R-algebra quasi-finite at every
character kernel in that fiber. No source-domain hypothesis is required here. -/
def QuasiFiniteAtOfFiniteCharacterFiberStatement : Prop :=
  ∀ (K : Type u) (R : Type v) (S : Type w) [Field K] [IsAlgClosed K]
    [CommRing R] [CommRing S]
    [Algebra K R] [Algebra K S] [Algebra R S] [IsScalarTower K R S]
    [Algebra.FiniteType K S] (χ : R →ₐ[K] K),
    (characterFiber (S := S) χ).Finite →
    ∀ f : S →ₐ[K] K, f ∈ characterFiber (S := S) χ →
      letI : (RingHom.ker f.toRingHom).IsPrime := RingHom.ker_isPrime f.toRingHom
      Algebra.QuasiFiniteAt R (RingHom.ker f.toRingHom)

/-- For an integral source, one finite nonempty actual character fiber implies
quasi-finiteness at the source generic point. Empty fibers do not suffice. -/
def GenericQuasiFiniteOfFiniteNonemptyCharacterFiberStatement : Prop :=
  ∀ (K : Type u) (R : Type v) (S : Type w) [Field K] [IsAlgClosed K]
    [CommRing R] [CommRing S] [IsDomain S]
    [Algebra K R] [Algebra K S] [Algebra R S] [IsScalarTower K R S]
    [Algebra.FiniteType K S] (χ : R →ₐ[K] K),
    (characterFiber (S := S) χ).Finite →
    (characterFiber (S := S) χ).Nonempty →
    Algebra.QuasiFiniteAt R (⊥ : Ideal S)





end NLA.TR06.Proposed

end
end

-- NLA.TR06.FiniteCharactersDefinitions
section

set_option autoImplicit false
noncomputable section
universe u v
namespace NLA.TR06.Proposed

/-- Finitely many actual K-valued characters force a finite-type algebra over
an algebraically closed field to be module finite, including nonreduced and
trivial algebras. No finite scheme-spectrum premise is assumed. -/
def FiniteAlgebraOfFiniteCharactersStatement : Prop :=
  ∀ (K : Type u) (A : Type v) [Field K] [IsAlgClosed K] [CommRing A]
    [Algebra K A] [Algebra.FiniteType K A],
    Set.Finite (Set.univ : Set (A →ₐ[K] K)) → Module.Finite K A


end NLA.TR06.Proposed

end
end

-- NLA.TR06.FiniteCharacters
section
/-
Copyright (c) 2026 George Stepaniants. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: George Stepaniants

Department of Computing and Mathematical Sciences, California Institute of
Technology. Original TR-06 mathematical proof: Matthew J. Colbrook.
-/

set_option autoImplicit false
noncomputable section
open Set TopologicalSpace
namespace NLA.TR06.Proposed

/-- Finite actual algebraically closed field-valued characters imply module
finiteness for a finite-type algebra, retaining all nilpotents. -/
theorem finite_algebra_of_finite_characters : FiniteAlgebraOfFiniteCharactersStatement := by
  classical
  intro K A _ _ _ _ _ hcharacters
  let : IsJacobsonRing A := isJacobsonRing_of_finiteType (A := K)
  let characterPrime : (A →ₐ[K] K) → PrimeSpectrum A := fun f =>
    ⟨RingHom.ker f.toRingHom, RingHom.ker_isPrime f.toRingHom⟩
  have hclosed : (closedPoints (PrimeSpectrum A)).Finite := by
    apply (hcharacters.image characterPrime).subset
    intro p hp
    let : p.asIdeal.IsMaximal := (PrimeSpectrum.isClosed_singleton_iff_isMaximal p).mp hp
    let : Field (A ⧸ p.asIdeal) := Ideal.Quotient.field p.asIdeal
    let : Module.Finite K (A ⧸ p.asIdeal) :=
      finite_of_finite_type_of_isJacobsonRing K (A ⧸ p.asIdeal)
    let lift : (A ⧸ p.asIdeal) →ₐ[K] K := IsAlgClosed.lift
    let f : A →ₐ[K] K := lift.comp (Ideal.Quotient.mkₐ K p.asIdeal)
    refine ⟨f, mem_univ _, ?_⟩
    apply PrimeSpectrum.ext
    change RingHom.ker (lift.toRingHom.comp (Ideal.Quotient.mk p.asIdeal)) = p.asIdeal
    rw [RingHom.ker_comp_of_injective _ lift.injective, Ideal.mk_ker]
  let : DiscreteTopology (PrimeSpectrum A) := JacobsonSpace.discreteTopology hclosed
  have hdim : Ring.KrullDimLE 0 A :=
    (PrimeSpectrum.discreteTopology_iff_finite_and_krullDimLE_zero.mp inferInstance).2
  exact (Module.finite_iff_krullDimLE_zero K A).mpr hdim

end NLA.TR06.Proposed

end
end

-- NLA.TR06.FiniteCharacterFiber
section
/-
Copyright (c) 2026 George Stepaniants. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: George Stepaniants
Department of Computing and Mathematical Sciences, California Institute of Technology.

The exact three intermediate statements were independently reviewed before proof.
Original TR-06 mathematical proof attribution: Matthew J. Colbrook.
-/

set_option autoImplicit false
noncomputable section
open Function Set

namespace NLA.TR06.Proposed

/-- The quotient character map is the prescribed precomposition and has exactly
as image the original characters that restrict to the given base character. -/
theorem quotient_character_correspondence : QuotientCharacterCorrespondenceStatement := by
  intro K R S _ _ _ _ _ _ _ χ
  let J := characterFiberIdeal (S := S) χ
  refine ⟨?_, ?_, ?_⟩
  · intro f _
    change (f.comp (Ideal.Quotient.mkₐ K J)).comp (IsScalarTower.toAlgHom K R S) = χ
    ext r
    have hm : algebraMap R S (r - algebraMap K R (χ r)) ∈ J := by
      apply Ideal.mem_map_of_mem
      simp [RingHom.mem_ker]
    have heq : Ideal.Quotient.mk J (algebraMap R S r) =
        Ideal.Quotient.mk J (algebraMap K S (χ r)) := by
      apply (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr
      simpa only [map_sub, ← IsScalarTower.algebraMap_apply K R S] using hm
    change f (Ideal.Quotient.mk J (algebraMap R S r)) = χ r
    rw [heq]
    exact f.commutes (χ r)
  · intro f _ g _ hfg
    ext x
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact DFunLike.congr_fun hfg s
  · intro f hf
    have hJ : J ≤ RingHom.ker f.toRingHom := by
      apply Ideal.map_le_iff_le_comap.mpr
      intro r hr
      change f (algebraMap R S r) = 0
      have hfr : f (algebraMap R S r) = χ r := DFunLike.congr_fun hf r
      rw [hfr]
      exact RingHom.mem_ker.mp hr
    let g := Ideal.Quotient.liftₐ J f (fun s hs => RingHom.mem_ker.mp (hJ hs))
    exact ⟨g, mem_univ _, Ideal.Quotient.liftₐ_comp J f _⟩

/-- Finite actual characters in a fiber give genuine quasi-finiteness at each
source-character prime, retaining nilpotents in the quotient fiber algebra. -/
theorem quasiFiniteAt_of_finite_character_fiber : QuasiFiniteAtOfFiniteCharacterFiberStatement := by
  classical
  intro K R S _ _ _ _ _ _ _ _ _ χ hfin f hf
  let q := RingHom.ker f.toRingHom
  let : q.IsPrime := RingHom.ker_isPrime f.toRingHom
  let J := characterFiberIdeal (S := S) χ
  have hquot : (Set.univ : Set ((S ⧸ J) →ₐ[K] K)).Finite :=
    (quotient_character_correspondence K R S χ).finite_iff_finite.mpr hfin
  let : Module.Finite K (S ⧸ J) := finite_algebra_of_finite_characters K (S ⧸ J) hquot
  let : Module.Finite R (S ⧸ J) := Module.Finite.of_restrictScalars_finite K R (S ⧸ J)
  have hunder : q.under R = RingHom.ker χ.toRingHom := by
    ext r
    change f (algebraMap R S r) = 0 ↔ χ r = 0
    rw [show f (algebraMap R S r) = χ r from DFunLike.congr_fun hf r]
  have hideal : (q.under R).map (algebraMap R S) = J :=
    congrArg (fun I : Ideal R => I.map (algebraMap R S)) hunder
  let : Module.Finite R (S ⧸ (q.under R).map (algebraMap R S)) := by
    rw [hideal]
    infer_instance
  let : Algebra.WeaklyQuasiFiniteAt R q := by
    dsimp only [Algebra.WeaklyQuasiFiniteAt, Algebra.QuasiFiniteAt]
    infer_instance
  let : Algebra.FiniteType R S := Algebra.FiniteType.of_restrictScalars_finiteType K R S
  exact Algebra.QuasiFiniteAt.of_weaklyQuasiFiniteAt q

/-- A finite nonempty actual character fiber controls the source generic point
when the source algebra is a domain. -/
theorem generic_quasiFinite_of_finite_nonempty_character_fiber :
    GenericQuasiFiniteOfFiniteNonemptyCharacterFiberStatement := by
  intro K R S _ _ _ _ _ _ _ _ _ _ χ hfin hnonempty
  obtain ⟨f, hf⟩ := hnonempty
  let : (RingHom.ker f.toRingHom).IsPrime := RingHom.ker_isPrime f.toRingHom
  let : Algebra.QuasiFiniteAt R (RingHom.ker f.toRingHom) :=
    quasiFiniteAt_of_finite_character_fiber K R S χ hfin f hf
  exact Algebra.QuasiFiniteAt.of_le (R := R) (Q := RingHom.ker f.toRingHom) bot_le


end NLA.TR06.Proposed

end
end

-- NLA.TR06.AdditionLocalization
section
/-
Copyright (c) 2026 George Stepaniants. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: George Stepaniants

Department of Computing and Mathematical Sciences, California Institute of
Technology. Original TR-06 mathematical proof: Matthew J. Colbrook.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Set
namespace NLA.TR06.Proposed

/-- One actual complex identifiable exact-rank tensor supplies generic
quasi-finiteness and a nonzero finite localization of actual addition. -/
theorem addition_finite_localization : AdditionFiniteLocalizationStatement := by
  classical
  intro d n r hd ⟨A, hrank, hident⟩
  let S := SegreSource d n r
  let R := AdditionImage d n r
  let : Algebra.FiniteType ℂ S := (segre_algebra_structure d n r).2
  obtain ⟨a, ha⟩ := hrank.1
  have hac : a ∈ closedRankOneProduct ℂ d n r := fun i => Or.inr (ha.1 i)
  have haf : a ∈ Set.range (characterTuple (d := d) (n := n) (r := r)) := by
    rw [range_characterTuple hd]
    exact hac
  obtain ⟨f, hf⟩ := haf
  let χ : R →ₐ[ℂ] ℂ := f.comp (additionAlgebraHom d n r).range.val
  have hsum (g : S →ₐ[ℂ] ℂ) (hg : g ∈ characterFiber (K := ℂ) (R := R) (S := S) χ) :
      (∑ i, characterTuple g i) = A := by
    have hgf : (∑ i, characterTuple g i) = ∑ i, characterTuple f i := by
      ext q
      let v : R := ⟨additionAlgebraHom d n r (MvPolynomial.X q), ⟨MvPolynomial.X q, rfl⟩⟩
      have hv := DFunLike.congr_fun hg v
      change g (additionAlgebraHom d n r (MvPolynomial.X q)) =
        f (additionAlgebraHom d n r (MvPolynomial.X q)) at hv
      simpa [additionAlgebraHom, characterTuple] using hv
    rw [hgf, hf, ha.2]
  have hfinite : (characterFiber (K := ℂ) (R := R) (S := S) χ).Finite := by
    have hpre := Set.Finite.preimage
      (characterTuple_injective (d := d) (n := n) (r := r)).injOn
      (closedAdditionFiber_finite_nonempty hrank hident).1
    apply hpre.subset
    intro g hg
    exact ⟨characterTuple_mem_closedProduct hd g, hsum g hg⟩
  have hnonempty : (characterFiber (K := ℂ) (R := R) (S := S) χ).Nonempty := by
    exact ⟨f, rfl⟩
  have hqf : Algebra.QuasiFiniteAt R (⊥ : Ideal S) :=
    generic_quasiFinite_of_finite_nonempty_character_fiber ℂ R S χ hfinite hnonempty
  let : Algebra.FiniteType R S := Algebra.FiniteType.of_restrictScalars_finiteType ℂ R S
  exact ⟨hqf, generic_finite_localization R S Subtype.val_injective hqf⟩

end NLA.TR06.Proposed

end
end

-- NLA.TR06.GenericUnramifiedDefinitions
section
/-
Proposed generic characteristic-zero unramifiedness statements, before proof.
No theorem asserting either proposition is declared here.
Formalization: George Stepaniants, Department of Computing and Mathematical
Sciences, California Institute of Technology.
-/

set_option autoImplicit false
noncomputable section
open Function
universe u v

namespace NLA.TR06.Proposed

/-- A dominant finite-type map of integral domains in characteristic zero that
is quasi-finite at the source generic point is unramified there. -/
def GenericUnramifiedAtStatement : Prop :=
  ∀ (R : Type u) (S : Type v) [CommRing R] [CommRing S]
    [IsDomain R] [IsDomain S] [CharZero R]
    [Algebra R S] [Algebra.FiniteType R S],
    Injective (algebraMap R S) →
    Algebra.QuasiFiniteAt R (⊥ : Ideal S) →
    Algebra.IsUnramifiedAt R (⊥ : Ideal S)

/-- Under the same hypotheses, one nonzero base denominator makes the entire
localized source formally unramified over the canonically localized base. -/
def GenericUnramifiedLocalizationStatement : Prop :=
  ∀ (R : Type u) (S : Type v) [CommRing R] [CommRing S]
    [IsDomain R] [IsDomain S] [CharZero R]
    [Algebra R S] [Algebra.FiniteType R S],
    Injective (algebraMap R S) →
    Algebra.QuasiFiniteAt R (⊥ : Ideal S) →
    ∃ r : R, r ≠ 0 ∧
      Algebra.FormallyUnramified (Localization.Away r)
        (Localization (Algebra.algebraMapSubmonoid S (Submonoid.powers r)))




end NLA.TR06.Proposed

end
end

-- NLA.TR06.GenericUnramified
section
/-
Copyright (c) 2026 George Stepaniants. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: George Stepaniants
Department of Computing and Mathematical Sciences, California Institute of Technology.
Original TR-06 mathematical proof attribution: Matthew J. Colbrook.

Exact intermediate statements independently reviewed before implementation.
-/

set_option autoImplicit false
noncomputable section
open Function Set

namespace NLA.TR06.Proposed

/-- The actual generic residue-field extension is finite by quasi-finiteness,
then separable in characteristic zero, giving unramifiedness at the zero prime. -/
theorem generic_unramified_at : GenericUnramifiedAtStatement := by
  intro R S _ _ _ _ _ _ _ hinj hqf
  let : FaithfulSMul R S := (faithfulSMul_iff_algebraMap_injective R S).mpr hinj
  let : Algebra.QuasiFiniteAt R (⊥ : Ideal S) := hqf
  let := Localization.AtPrime.algebraOfLiesOver (⊥ : Ideal R) (⊥ : Ideal S)
  let : Module.Finite (⊥ : Ideal R).ResidueField (⊥ : Ideal S).ResidueField := inferInstance
  let : CharZero (⊥ : Ideal R).ResidueField := IsFractionRing.charZero_of_isFractionRing R
  apply (Algebra.isUnramifiedAt_iff_map_eq R (⊥ : Ideal R) (⊥ : Ideal S)).mpr
  refine ⟨inferInstance, ?_⟩
  rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_bot, Ideal.map_bot]

/-- The unramified source denominator can be replaced by a nonzero base
multiple using the finite Zariski Main envelope and an integral relation. -/
theorem generic_unramified_localization : GenericUnramifiedLocalizationStatement := by
  classical
  intro R S _ _ _ _ _ _ _ hinj hqf
  let : Algebra.QuasiFiniteAt R (⊥ : Ideal S) := hqf
  let : Algebra.IsUnramifiedAt R (⊥ : Ideal S) := generic_unramified_at R S hinj hqf
  obtain ⟨s, hs, hunram⟩ :=
    Algebra.exists_formallyUnramified_of_isUnramifiedAt (R := R) (⊥ : Ideal S)
  have hs0 : s ≠ 0 := by simpa using hs
  obtain ⟨A, hA, t, ht, hbij⟩ :=
    Algebra.QuasiFiniteAt.exists_fg_and_exists_notMem_and_awayMap_bijective (R := R) (⊥ : Ideal S)
  let : Module.Finite R A := ⟨(Submodule.fg_top A.toSubmodule).mpr hA⟩
  have ht0 : t.val ≠ 0 := by simpa using ht
  obtain ⟨a, m, ha⟩ := Localization.awayMap_surjective_iff.mp hbij.surjective s
  have haval : a.val = t.val ^ m * s := ha
  have ha0 : a ≠ 0 := by
    intro h
    have hval : a.val = 0 := congrArg Subtype.val h
    exact (mul_ne_zero (pow_ne_zero m ht0) hs0) (haval.symm.trans hval)
  obtain ⟨r, hr, hdiv⟩ := (IsIntegral.of_finite R a).isAlgebraic.exists_nonzero_dvd
    (mem_nonZeroDivisors_of_ne_zero ha0)
  have hsr : s ∣ algebraMap R S r := by
    have hsaval : s ∣ a.val := ⟨t.val ^ m, by rw [haval, mul_comm]⟩
    have hmap : a.val ∣ algebraMap R S r := by
      simpa only [AlgHom.commutes, Subalgebra.val_apply] using (map_dvd A.val hdiv)
    exact hsaval.trans hmap
  have hsub : (↑(PrimeSpectrum.basicOpen (algebraMap R S r)) : Set (PrimeSpectrum S)) ⊆
      Algebra.unramifiedLocus R S := by
    apply Subset.trans ?_ (Algebra.basicOpen_subset_unramifiedLocus_iff.mpr hunram)
    intro p hp
    change algebraMap R S r ∉ p.asIdeal at hp
    change s ∉ p.asIdeal
    intro hsp
    obtain ⟨b, hb⟩ := hsr
    apply hp
    rw [hb]
    exact p.asIdeal.mul_mem_right b hsp
  let : Algebra.FormallyUnramified R (Localization.Away (algebraMap R S r)) :=
    Algebra.basicOpen_subset_unramifiedLocus_iff.mp hsub
  refine ⟨r, hr, ?_⟩
  let Sr := Localization (Algebra.algebraMapSubmonoid S (Submonoid.powers r))
  let : IsLocalization.Away (algebraMap R S r) Sr := by
    simpa only [Algebra.algebraMapSubmonoid_powers] using
      (inferInstance : IsLocalization (Algebra.algebraMapSubmonoid S (Submonoid.powers r)) Sr)
  let e : Localization.Away (algebraMap R S r) ≃ₐ[S] Sr :=
    IsLocalization.algEquiv (Submonoid.powers (algebraMap R S r)) _ _
  let : Algebra.FormallyUnramified R Sr :=
    Algebra.FormallyUnramified.of_equiv (e.restrictScalars R)
  exact Algebra.FormallyUnramified.of_restrictScalars R (Localization.Away r) Sr


end NLA.TR06.Proposed

end
end

