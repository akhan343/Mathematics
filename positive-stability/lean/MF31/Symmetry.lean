module

public import MF31.ThroughSix
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.LinearAlgebra.Matrix.Circulant

/-!
# Restrictions with disjoint coordinate supports and involutive symmetries

A P²-matrix restricts to a P²-matrix on an invariant subspace possessing
a basis of pairwise disjoint supports, in that basis. For a coordinate
involution the two natural orbit bases have this property, and the
complex spectrum is the union of the two restricted spectra.
-/

@[expose] public section

namespace MF31
open Matrix
noncomputable section

variable {n k : ℕ}
local notation "Mat" n => Matrix (Fin n) (Fin n) ℝ

/-- The reverse implication of the strict sign test. -/
theorem IsP.of_sign {A : Mat n}
    (h : ∀ x : Fin n → ℝ, x ≠ 0 → ∃ i, 0 < x i * (A *ᵥ x) i) : IsP A := by
  intro s _
  rw [Matrix.principalMinor_def]
  let e : s → Fin n := Subtype.val
  let B := A.submatrix e e
  have hs (x : s → ℝ) (hx : x ≠ 0) : ∃ i, 0 < x i * (B *ᵥ x) i := by
    have hi : Function.Injective e := Subtype.val_injective
    have he : Function.extend e x 0 ≠ 0 := by
      intro he
      apply hx
      funext i
      exact (hi.extend_apply x 0 i).symm.trans (congrFun he (e i))
    obtain ⟨i, hp⟩ := h _ he
    rw [Matrix.mulVec_extend_zero hi] at hp
    by_cases h' : ∃ j, e j = i
    · obtain ⟨j,rfl⟩ := h'
      rw [hi.extend_apply] at hp
      exact ⟨j,hp⟩
    · rw [Function.extend_apply' _ _ i h'] at hp
      simp at hp
  let P (t : ℝ) := (1-t) • B + t • (1 : Matrix s s ℝ)
  have hc : Continuous P := by unfold P; fun_prop
  change 0 < B.det
  by_contra! hdet
  obtain ⟨t,ht,ht'⟩ := intermediate_value_Icc zero_le_one hc.matrix_det.continuousOn
    (show (0:ℝ) ∈ Set.Icc (P 0).det (P 1).det by simp [P,hdet])
  obtain ⟨x,hx,he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr ht'
  obtain ⟨i,hi⟩ := hs x hx
  unfold P at he
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at he
  have he' : (1-t) * (B *ᵥ x) i + t * x i = 0 := congrFun he i
  have hsq : 0 < (x i)^2 := sq_pos_of_ne_zero (left_ne_zero_of_mul hi.ne')
  have hp : 0 < (1-t) * (x i * (B *ᵥ x) i) + t * (x i)^2 := by
    rcases ht.1.eq_or_lt with h0|h0
    · simpa [← h0] using hi
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) hi.le)
        (mul_pos h0 hsq)
  linarith only [hp, congrArg (x i * ·) he']

/-- A matrix with pairwise disjoint column supports. -/
def DisjointColumns (U : Matrix (Fin n) (Fin k) ℝ) : Prop :=
  ∀ i j l, U i j ≠ 0 → U i l ≠ 0 → j = l

/-- An intertwining injection with disjoint column supports preserves the P condition. -/
theorem IsP.of_intertwining {A : Mat n} {B : Mat k} (h : IsP A)
    (U : Matrix (Fin n) (Fin k) ℝ) (hi : Function.Injective U.mulVec)
    (hd : DisjointColumns U) (he : A * U = U * B) : IsP B := by
  apply IsP.of_sign
  intro x hx
  have hu : U *ᵥ x ≠ 0 := fun h₀ => hx (hi (h₀.trans (mulVec_zero U).symm))
  obtain ⟨i,hp⟩ := h.sign _ hu
  rw [Matrix.mulVec_mulVec, he, ← Matrix.mulVec_mulVec] at hp
  obtain ⟨j,hj⟩ : ∃ j, U i j ≠ 0 := by
    by_contra! hz
    simp [Matrix.mulVec, dotProduct, hz] at hp
  have row (v : Fin k → ℝ) : (U *ᵥ v) i = U i j * v j := by
    unfold Matrix.mulVec dotProduct
    apply Finset.sum_eq_single j
    · intro l _ hl
      have hz : U i l = 0 := by_contra fun hne => hl (hd i l j hne hj)
      exact mul_eq_zero_of_left hz _
    · simp
  rw [row,row] at hp
  refine ⟨j, pos_of_mul_pos_right ?_ (sq_nonneg (U i j))⟩
  convert hp using 1
  ring

/-- P² is inherited in a basis of disjoint supports. -/
theorem IsP2.of_intertwining {A : Mat n} {B : Mat k} (h : IsP2 A)
    (U : Matrix (Fin n) (Fin k) ℝ) (hi : Function.Injective U.mulVec)
    (hd : DisjointColumns U) (he : A * U = U * B) : IsP2 B := by
  refine ⟨h.1.of_intertwining U hi hd he, h.2.of_intertwining U hi hd ?_⟩
  rw [Matrix.mul_assoc, he, ← Matrix.mul_assoc, he, Matrix.mul_assoc]

namespace Symmetry

variable (τ : Fin n → Fin n) (alt : Bool)

/-- The symmetric block (false) keeps one coordinate from each orbit.
The antisymmetric block (true) omits fixed points. -/
def reps : Finset (Fin n) :=
  Finset.univ.filter (fun i => if alt then i < τ i else i ≤ τ i)

abbrev dim := (reps τ alt).card

def rep (j : Fin (dim τ alt)) : Fin n := ((reps τ alt).equivFin.symm j).val

theorem rep_injective : Function.Injective (rep τ alt) :=
  Subtype.val_injective.comp (reps τ alt).equivFin.symm.injective

theorem rep_mem (j : Fin (dim τ alt)) : rep τ alt j ∈ reps τ alt :=
  ((reps τ alt).equivFin.symm j).property

private theorem rep_le (j : Fin (dim τ alt)) : rep τ alt j ≤ τ (rep τ alt j) := by
  have h := (Finset.mem_filter.mp (rep_mem τ alt j)).2
  split at h
  · exact h.le
  · exact h

private theorem rep_exists {i : Fin n} (hi : i ∈ reps τ alt) :
    ∃ j, rep τ alt j = i :=
  ⟨(reps τ alt).equivFin ⟨i,hi⟩, by simp [rep]⟩

variable {τ} (hτ : Function.Involutive τ)
include hτ in
private theorem rep_partner {j k : Fin (dim τ alt)} (he : τ (rep τ alt j) = rep τ alt k) :
    j = k := by
  have hj := rep_le τ alt j
  have hk := rep_le τ alt k
  rw [← he,hτ] at hk
  exact rep_injective τ alt ((le_antisymm hj hk).trans he)

variable (τ) (R : Type) [Field R]

def sgn : R := if alt then -1 else 1

/-- Columns are coordinate vectors at fixed points or signed sums on pairs. -/
def lift : Matrix (Fin n) (Fin (dim τ alt)) R :=
  Matrix.of fun i j => if i = rep τ alt j then 1 else
    if τ i = rep τ alt j then sgn alt R else 0

variable {τ}

include hτ in
private theorem lift_rep (j k : Fin (dim τ alt)) :
    lift τ alt R (rep τ alt j) k = if j = k then 1 else 0 := by
  by_cases he : j = k
  · simp [he,lift]
  have h₁ : rep τ alt j ≠ rep τ alt k := (rep_injective τ alt).ne he
  have h₂ : τ (rep τ alt j) ≠ rep τ alt k := fun h => he (rep_partner alt hτ h)
  simp [lift,h₁,h₂,he]

include hτ in
private theorem lift_flip (i : Fin n) (j : Fin (dim τ alt)) :
    lift τ alt R (τ i) j = sgn alt R * lift τ alt R i j := by
  have he : i = rep τ alt j → τ i = rep τ alt j → alt = false := by
    rintro rfl h
    cases alt
    · rfl
    · have hh := (Finset.mem_filter.mp (rep_mem τ true j)).2
      simp [h] at hh
  simp only [lift, Matrix.of_apply, hτ i]
  split_ifs with h₁ h₂ h₃
  · simp [sgn, he h₂ h₁]
  · cases alt <;> simp [sgn]
  · simp
  · simp

include hτ in
private theorem lift_read (x : Fin (dim τ alt) → R) (i : Fin (dim τ alt)) :
    (lift τ alt R *ᵥ x) (rep τ alt i) = x i := by
  simp [Matrix.mulVec,dotProduct,lift_rep alt hτ R]

include hτ in
theorem lift_injective : Function.Injective (lift τ alt R).mulVec := by
  intro x y e
  funext i
  rw [← lift_read alt hτ R x i, e, lift_read alt hτ R]

include hτ in
theorem lift_disjoint : DisjointColumns (lift τ alt ℝ) := by
  intro i j k hj hk
  have aux (l : Fin (dim τ alt)) (hl : lift τ alt ℝ i l ≠ 0) :
      i = rep τ alt l ∨ τ i = rep τ alt l := by
    by_contra! hn
    exact hl (by simp [lift, hn])
  rcases aux j hj with h|h <;> rcases aux k hk with g|g
  · exact rep_injective τ alt (h.symm.trans g)
  · exact rep_partner alt hτ ((congrArg τ h.symm).trans g)
  · exact (rep_partner alt hτ ((congrArg τ g.symm).trans h)).symm
  · exact rep_injective τ alt (h.symm.trans g)

variable [CharZero R]
include hτ in
private theorem eq_on_reps {x y : Fin n → R}
    (hx : ∀ i, x (τ i) = sgn alt R * x i) (hy : ∀ i, y (τ i) = sgn alt R * y i)
    (he : ∀ j, x (rep τ alt j) = y (rep τ alt j)) : x = y := by
  have hr (i : Fin n) (hi : i ∈ reps τ alt) : x i = y i := by
    obtain ⟨j,rfl⟩ := rep_exists τ alt hi
    exact he j
  funext i
  rcases lt_trichotomy i (τ i) with h|h|h
  · exact hr i (by cases alt <;> simp [reps,h,h.le])
  · cases alt
    · exact hr i (by simpa [reps] using h.le)
    · have hz (f : Fin n → R) (hf : ∀ j, f (τ j) = sgn true R * f j) : f i = 0 := by
        have h' := hf i
        rw [← h] at h'
        exact neg_eq_self.mp (by simpa [sgn] using h'.symm)
      rw [hz x hx,hz y hy]
  · have hu := hr (τ i) (by cases alt <;> simp [reps,hτ i,h,h.le])
    rw [← hτ i,hx,hy,hu]

section Operations
omit [CharZero R]
include hτ

private theorem lifted_flip (x : Fin (dim τ alt) → R) (i : Fin n) :
    (lift τ alt R *ᵥ x) (τ i) = sgn alt R * (lift τ alt R *ᵥ x) i := by
  simp only [Matrix.mulVec, dotProduct, lift_flip alt hτ R, Finset.mul_sum, mul_assoc]

/-- Simultaneous permutation of the rows and columns is equivalent to commuting
with the permutation action on vectors. We need the forward direction. -/
private theorem equivariant (A : Matrix (Fin n) (Fin n) R)
    (hA : ∀ i j, A (τ i) (τ j) = A i j) (x : Fin n → R) :
    (A *ᵥ x) ∘ τ = A *ᵥ (x ∘ τ) := by
  funext i
  have he := Equiv.sum_comp (hτ.toPerm τ) (fun j => A (τ i) j * x j)
  change (∑ j, A (τ i) (τ j) * x (τ j)) = _ at he
  simp only [hA] at he
  exact he.symm

end Operations

include hτ in
theorem lift_span (x : Fin n → R) (hx : ∀ i, x (τ i) = sgn alt R * x i) :
    lift τ alt R *ᵥ (x ∘ rep τ alt) = x := by
  apply eq_on_reps alt hτ R (lifted_flip alt hτ R _) hx
  exact fun i => lift_read alt hτ R _ i

/-- The operator induced on the symmetric or antisymmetric orbit coordinates. -/
def block (τ : Fin n → Fin n) (alt : Bool) (A : Mat n) : Mat (dim τ alt) :=
  (A * lift τ alt ℝ).submatrix (rep τ alt) id

include hτ in
theorem intertwine (A : Mat n) (hA : ∀ i j, A (τ i) (τ j) = A i j) :
    A * lift τ alt ℝ = lift τ alt ℝ * block τ alt A := by
  ext i j
  let x : Fin n → ℝ := fun l => lift τ alt ℝ l j
  have hcol : x ∘ τ = sgn alt ℝ • x := funext fun l => lift_flip alt hτ ℝ l j
  have hx (l : Fin n) : (A *ᵥ x) (τ l) = sgn alt ℝ * (A *ᵥ x) l := by
    have e := equivariant hτ ℝ A hA x
    rw [hcol, Matrix.mulVec_smul] at e
    exact congrFun e l
  exact (congrFun (lift_span alt hτ ℝ (A *ᵥ x) hx) i).symm

include hτ in
theorem block_isP2 (A : Mat n) (h : IsP2 A) (hA : ∀ i j, A (τ i) (τ j) = A i j) :
    IsP2 (block τ alt A) :=
  h.of_intertwining _ (lift_injective alt hτ ℝ) (lift_disjoint alt hτ) (intertwine alt hτ A hA)

private theorem as_vector (A : Mat n) (z : ℂ) :
    z ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ)) ↔
    ∃ x : Fin n → ℂ, x ≠ 0 ∧ A.map (algebraMap ℝ ℂ) *ᵥ x = z • x := by
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot, Matrix.eval_charpoly,
      Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal, ← Matrix.exists_mulVec_eq_zero_iff]
  simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero, eq_comm]

private theorem lift_complex :
    (lift τ alt ℝ).map (algebraMap ℝ ℂ) = lift τ alt ℂ := by
  ext i j
  simp only [Matrix.map_apply, lift, Matrix.of_apply]
  split_ifs <;> cases alt <;> simp [sgn]

include hτ in
private theorem complex_action (A : Mat n) (hA : ∀ i j, A (τ i) (τ j) = A i j)
    (x : Fin (dim τ alt) → ℂ) :
    A.map (algebraMap ℝ ℂ) *ᵥ (lift τ alt ℂ *ᵥ x) =
      lift τ alt ℂ *ᵥ ((block τ alt A).map (algebraMap ℝ ℂ) *ᵥ x) := by
  have e := congrArg (fun M => M.map (algebraMap ℝ ℂ)) (intertwine alt hτ A hA)
  simp only [Matrix.map_mul, lift_complex] at e
  rw [Matrix.mulVec_mulVec, e, Matrix.mulVec_mulVec]

include hτ in
private theorem eigen_sign (A : Mat n) (hA : ∀ i j, A (τ i) (τ j) = A i j)
    (z : ℂ) (hz : z ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ))) :
    ∃ (alt : Bool) (x : Fin n → ℂ), x ≠ 0 ∧
      A.map (algebraMap ℝ ℂ) *ᵥ x = z • x ∧
      ∀ i, x (τ i) = sgn alt ℂ * x i := by
  obtain ⟨x,hx,he⟩ := (as_vector A z).mp hz
  by_cases hp : x + x ∘ τ = 0
  · refine ⟨true,x,hx,he,?_⟩
    intro i
    have e : x i + x (τ i) = 0 := congrFun hp i
    simpa [sgn] using (eq_neg_of_add_eq_zero_right e)
  refine ⟨false, x + x ∘ τ, hp, ?_, ?_⟩
  · have hh (i j : Fin n) :
        A.map (algebraMap ℝ ℂ) (τ i) (τ j) = A.map (algebraMap ℝ ℂ) i j := by
      simp only [Matrix.map_apply,hA]
    rw [Matrix.mulVec_add, ← equivariant hτ ℂ _ hh x, he, smul_add]
    rfl
  · intro i
    simp [sgn, hτ i, add_comm]

include hτ in
/-- The two restricted spectra cover the full complex spectrum, in every order. -/
theorem spectral_iff (A : Mat n) (hA : ∀ i j, A (τ i) (τ j) = A i j) (z : ℂ) :
    z ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ)) ↔
      ∃ b : Bool, z ∈ spectrum ℂ ((block τ b A).map (algebraMap ℝ ℂ)) := by
  constructor
  · intro hz
    obtain ⟨b,x,hx,he,hf⟩ := eigen_sign hτ A hA z hz
    have hl := lift_span b hτ ℂ x hf
    refine ⟨b, (as_vector _ z).mpr ⟨x ∘ rep τ b,?_,?_⟩⟩
    · intro hw
      exact hx (hl.symm.trans (by rw [hw, Matrix.mulVec_zero]))
    · apply lift_injective b hτ ℂ
      rw [← complex_action b hτ A hA, hl, he, Matrix.mulVec_smul, hl]
  · rintro ⟨b,hb⟩
    obtain ⟨x,hx,he⟩ := (as_vector _ z).mp hb
    refine (as_vector A z).mpr ⟨lift τ b ℂ *ᵥ x,?_,?_⟩
    · intro hz
      exact hx (lift_injective b hτ ℂ (hz.trans (Matrix.mulVec_zero _).symm))
    · rw [complex_action b hτ A hA, he, Matrix.mulVec_smul]

include hτ in
theorem stable_iff (A : Mat n) (hA : ∀ i j, A (τ i) (τ j) = A i j) :
    Stable A ↔ ∀ b, Stable (block τ b A) := by
  constructor
  · intro h b z hz
    exact h z ((spectral_iff hτ A hA z).mpr ⟨b,hz⟩)
  · intro h z hz
    obtain ⟨b,hb⟩ := (spectral_iff hτ A hA z).mp hz
    exact h b z hb

include hτ in
theorem dim_total : dim τ false + dim τ true = n := by
  have hcard : dim τ true =
      (Finset.univ.filter (fun i => ¬i ≤ τ i)).card := by
    apply Finset.card_equiv (hτ.toPerm τ)
    intro i
    change _ ↔ τ i ∈ _
    simp [reps, hτ i]
  rw [hcard]
  simpa [dim, reps] using
    (Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i => i ≤ τ i))

theorem dim_fixed :
    dim τ false = dim τ true + (Finset.univ.filter (fun i => τ i = i)).card := by
  have he : reps τ false = reps τ true ∪ (Finset.univ.filter (fun i => τ i = i)) := by
    ext i
    simp [reps, le_iff_lt_or_eq, eq_comm]
  have hd : Disjoint (reps τ true) (Finset.univ.filter (fun i => τ i = i)) := by
    rw [Finset.disjoint_left]
    intro i hi hi'
    have hi₁ : i < τ i := by simpa [reps] using hi
    exact hi₁.ne' (Finset.mem_filter.mp hi').2
  unfold dim
  rw [he, Finset.card_union_of_disjoint hd]

include hτ in
theorem stable_of_orbits (A : Mat n) (h : IsP2 A) (hA : ∀ i j, A (τ i) (τ j) = A i j)
    (hc : dim τ false ≤ 6) : Stable A := by
  apply (stable_iff hτ A hA).mpr
  intro b
  have hs : dim τ b ≤ 6 := by
    have he := dim_fixed (τ := τ)
    cases b <;> omega
  exact stability_through_six _ hs _ (block_isP2 b hτ A h hA)

end Symmetry

/-- A counterexample of least order has no nonidentity coordinate involution. -/
theorem minimal_involution (A : Mat n) (h : IsP2 A) (hu : ¬Stable A)
    (hmin : ∀ k < n, ∀ B : Mat k, IsP2 B → Stable B)
    (τ : Fin n → Fin n) (hτ : Function.Involutive τ)
    (hA : ∀ i j, A (τ i) (τ j) = A i j) : τ = id := by
  funext i
  change τ i = i
  by_contra hn
  have hpos : 0 < Symmetry.dim τ true := by
    apply Finset.card_pos.mpr
    rcases lt_or_gt_of_ne hn with h|h
    · exact ⟨τ i,by simpa [Symmetry.reps, hτ i] using h⟩
    · exact ⟨i,by simpa [Symmetry.reps] using h⟩
  have he := Symmetry.dim_total hτ
  have hf := Symmetry.dim_fixed (τ := τ)
  apply hu
  apply (Symmetry.stable_iff hτ A hA).mpr
  intro b
  exact hmin _ (by cases b <;> omega) _ (Symmetry.block_isP2 b hτ A h hA)

/-- Simultaneous permutations of rows and columns leaving A unchanged. -/
def Symmetry.permutations (A : Mat n) : Subgroup (Equiv.Perm (Fin n)) where
  carrier := {τ | ∀ i j, A (τ i) (τ j) = A i j}
  one_mem' _ _ := rfl
  mul_mem' {τ σ} ht hs i j := (ht (σ i) (σ j)).trans (hs i j)
  inv_mem' {τ} ht i j := by simpa using (ht (τ.symm i) (τ.symm j)).symm

/-- The group of permutation symmetries of a least-order counterexample
has odd order. -/
theorem minimal_odd_permutations (A : Mat n) (h : IsP2 A) (hu : ¬Stable A)
    (hmin : ∀ k < n, ∀ B : Mat k, IsP2 B → Stable B) :
    Odd (Nat.card (Symmetry.permutations A)) := by
  by_contra hn
  rw [Nat.not_odd_iff_even, even_iff_two_dvd] at hn
  obtain ⟨g,hg⟩ := exists_prime_orderOf_dvd_card' 2 hn
  have he : g * g = 1 := by rw [← sq, ← hg, pow_orderOf_eq_one]
  have hi : Function.Involutive g.val := by
    intro i
    exact congrArg (fun t : Symmetry.permutations A => t.val i) he
  have hg' : g = 1 := Subtype.ext (Equiv.ext fun i =>
    congrFun (minimal_involution A h hu hmin g.val hi g.property) i)
  rw [hg',orderOf_one] at hg
  contradiction

/-- An involution with at most six orbits reduces the two-power problem to
two instances of order at most six. The number of orbits is (n+fixed)/2. -/
theorem stability_involution (A : Mat n) (h : IsP2 A)
    (τ : Fin n → Fin n) (hτ : Function.Involutive τ)
    (hA : ∀ i j, A (τ i) (τ j) = A i j)
    (hc : n + (Finset.univ.filter (fun i => τ i = i)).card ≤ 12) : Stable A := by
  apply Symmetry.stable_of_orbits hτ A h hA
  have h₁ := Symmetry.dim_total hτ
  have h₂ := Symmetry.dim_fixed (τ := τ)
  omega

/-- Simultaneous reversal of rows and columns is enough through order twelve. -/
theorem stability_centrosymmetric (A : Mat n) (h : IsP2 A)
    (hA : ∀ i j, A i.rev j.rev = A i j) (hn : n ≤ 12) : Stable A := by
  apply Symmetry.stable_of_orbits (τ := Fin.rev) (fun i => Fin.rev_rev i) A h hA
  unfold Symmetry.dim
  refine (Finset.card_le_card_of_injOn Fin.val ?_ Fin.val_injective.injOn).trans
    (show (Finset.range 6).card ≤ 6 by simp)
  intro i he
  have hh : i ≤ i.rev := by simpa [Symmetry.reps] using he
  simp only [Fin.le_def, Fin.val_rev] at hh
  exact Finset.mem_range.mpr (by omega)

/-- Translation by half a period gives the fixed-point-free involution for
every even-order circulant. -/
theorem stability_circulant_even (f : Fin n → ℝ) (h : IsP2 (Matrix.circulant f))
    (he : Even n) (hn : n ≤ 12) : Stable (Matrix.circulant f) := by
  by_cases hn₀ : n = 0
  · exact stability_through_six _ (by omega) _ h
  obtain ⟨m,rfl⟩ := he
  let : NeZero (m+m) := ⟨hn₀⟩
  let a : Fin (m+m) := ⟨m,by omega⟩
  let τ (i : Fin (m+m)) := i + a
  have hi : Function.Involutive τ := by
    intro i
    apply Fin.ext
    simp only [τ, Fin.val_add_eq_ite, a]
    split_ifs <;> omega
  have hf : (Finset.univ.filter fun i => τ i = i) = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro i hi'
    have hval := congrArg Fin.val (Finset.mem_filter.mp hi').2
    simp only [τ, Fin.val_add_eq_ite, a] at hval
    split at hval <;> omega
  apply stability_involution _ h τ hi
  · intro i j
    simp only [Matrix.circulant_apply, τ, add_sub_add_right_eq_sub]
  · simpa [hf] using hn

end
end MF31

#print axioms MF31.IsP2.of_intertwining
#print axioms MF31.Symmetry.block_isP2
#print axioms MF31.Symmetry.stable_iff
#print axioms MF31.minimal_involution
#print axioms MF31.minimal_odd_permutations
#print axioms MF31.stability_involution
#print axioms MF31.stability_centrosymmetric
#print axioms MF31.stability_circulant_even
