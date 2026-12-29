import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Pi
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The repeated-row construction in a matrix pencil.
The three row types are singleton, paired, and unused. Columns are labelled or
unused. Binary vectors are normalized to (1,x), with pairwise distinct slopes.
Tangent generators are actual coordinate variations of the three factors.
The transfer identities below concern columns with a fourth, coefficient mode. -/

namespace TR05.Rows
set_option autoImplicit false
open Module
noncomputable section

abbrev Binary := ℝ × ℝ
def line (a : ℝ) : Binary := (1, a)

theorem line_ne_zero (a : ℝ) : line a ≠ 0 := by
  intro h
  have e := congrArg Prod.fst h
  exact one_ne_zero (α := ℝ) e

theorem binary_two {a b : ℝ} (h : a ≠ b) (U : Submodule ℝ Binary)
    (ha : line a ∈ U) (hb : line b ∈ U) : U = ⊤ := by
  apply top_unique
  intro v _
  have e : (b - a) • v = (b * v.1 - v.2) • line a + (v.2 - a * v.1) • line b := by
    ext <;> simp [line] <;> ring
  have hw := U.add_mem (U.smul_mem (b * v.1 - v.2) ha) (U.smul_mem (v.2 - a * v.1) hb)
  rw [← e] at hw
  simpa only [inv_smul_smul₀ (sub_ne_zero.mpr h.symm)] using U.smul_mem (b-a)⁻¹ hw

section Pencil

variable {J K L H : Type}
/-- J indexes singleton labels and K indexes pairs. -/
abbrev Label (J K : Type) := J ⊕ (K × Bool)
abbrev Row (J K L : Type) := J ⊕ K ⊕ L
abbrev Col (J K H : Type) := Label J K ⊕ H

def row : Label J K → Row J K L
  | .inl j => .inl j
  | .inr (k,_) => .inr (.inl k)

/-- At the centre one can change the binary vector freely. Varying the
row or column produces the centre's binary line in the corresponding strip. -/
def variations (x : Label J K → ℝ) (u : Row J K L) (v : Col J K H) : Set Binary :=
  {w | ∃ s : Label J K, (row s = u ∧ Sum.inl s = v) ∨
    ((row s = u ∨ Sum.inl s = v) ∧ w = line (x s))}

def cell (x : Label J K → ℝ) (u : Row J K L) (v : Col J K H) : Submodule ℝ Binary :=
  Submodule.span ℝ (variations x u v)

theorem occupied (x : Label J K → ℝ) (hx : Function.Injective x)
    (s t : Label J K) : cell x (row (L := L) t) (Sum.inl (β := H) s) = ⊤ := by
  by_cases e : t = s
  · subst t
    apply top_unique
    intro w _
    exact Submodule.subset_span ⟨s,.inl ⟨rfl,rfl⟩⟩
  · apply binary_two (a := x t) (b := x s) (fun h => e (hx h))
    · exact Submodule.subset_span ⟨t,.inr ⟨.inl rfl,rfl⟩⟩
    · exact Submodule.subset_span ⟨s,.inr ⟨.inr rfl,rfl⟩⟩

theorem paired (x : Label J K → ℝ) (hx : Function.Injective x) (k : K) (h : H) :
    cell x (.inr (.inl (β := L) k)) (.inr h) = ⊤ := by
  apply binary_two (a := x (.inr (k,false))) (b := x (.inr (k,true))) (fun he => by
    simpa using hx he)
  · exact Submodule.subset_span ⟨.inr (k,false), .inr ⟨.inl rfl,rfl⟩⟩
  · exact Submodule.subset_span ⟨.inr (k,true), .inr ⟨.inl rfl,rfl⟩⟩

theorem unused_row (x : Label J K → ℝ) (l : L) (s : Label J K) :
    cell x (.inr (.inr l)) (.inl (β := H) s) = Submodule.span ℝ {line (x s)} := by
  unfold cell
  congr 1
  ext w
  have no (t : Label J K) : row t ≠ Sum.inr (.inr l) := by
    rcases t with j | ⟨k,b⟩ <;> simp [row]
  simp [variations, no]

theorem unused_col (x : Label J K → ℝ) (j : J) (h : H) :
    cell x (.inl (β := K ⊕ L) j) (.inr h) = Submodule.span ℝ {line (x (.inl j))} := by
  unfold cell
  congr 1
  ext w
  have test (t : Label J K) : row (L := L) t = .inl j ↔ t = .inl j := by
    rcases t with i | ⟨k,b⟩ <;> simp [row]
  simp [variations, test]

theorem unused_both (x : Label J K → ℝ) (l : L) (h : H) :
    cell x (.inr (.inr l)) (.inr h) = ⊥ := by
  have no (t : Label J K) : row t ≠ Sum.inr (.inr l) := by
    rcases t with j | ⟨k,b⟩ <;> simp [row]
  simp [cell, variations, no]

variable [Fintype J] [Fintype K] [Fintype L] [Fintype H]

/-- The sum of the pencil tangent spaces expressed using the two-dimensional
binary cells of the array.  Every generator lives in a single cell. -/
def tangentSum (x : Label J K → ℝ) :
    Submodule ℝ ((Col J K H × Row J K L) → Binary) := by
  classical
  exact ⨆ i : Col J K H × Row J K L,
    (cell x i.2 i.1).map (LinearMap.single ℝ (fun _ => Binary) i)

private def piEquiv {ι E : Type} [AddCommGroup E] [Module ℝ E] (f : ι → Submodule ℝ E) :
    Submodule.pi Set.univ f ≃ₗ[ℝ] (∀ i, f i) where
  toFun x i := ⟨x.val i, x.property i trivial⟩
  invFun x := ⟨fun i => (x i).val, fun i _ => (x i).property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem full_cell : finrank ℝ (⊤ : Submodule ℝ Binary) = 2 := by
  simp [Binary, finrank_prod]

omit [Fintype H] in
private theorem occupied_count (x : Label J K → ℝ) (hx : Function.Injective x)
    (s : Label J K) :
    (∑ r : Row J K L, finrank ℝ (cell x r (Sum.inl (β := H) s))) =
      Fintype.card J * 2 + (Fintype.card K * 2 + Fintype.card L) := by
  have e₁ (j : J) : cell x (.inl (β := K ⊕ L) j) (.inl (β := H) s) = ⊤ :=
    occupied x hx s (.inl j)
  have e₂ (k : K) : cell x (.inr (.inl (β := L) k)) (.inl (β := H) s) = ⊤ :=
    occupied x hx s (.inr (k,false))
  have a (j : J) : finrank ℝ (cell x (.inl (β := K ⊕ L) j) (.inl (β := H) s)) = 2 := by
    rw [e₁, full_cell]
  have b (k : K) : finrank ℝ (cell x (.inr (.inl (β := L) k)) (.inl (β := H) s)) = 2 := by
    rw [e₂, full_cell]
  have c (l : L) : finrank ℝ (cell x (.inr (.inr l)) (.inl (β := H) s)) = 1 := by
    rw [unused_row, finrank_span_singleton (line_ne_zero _)]
  simp [Row, Fintype.sum_sum_type, a, b, c]

omit [Fintype H] in
private theorem unused_count (x : Label J K → ℝ) (hx : Function.Injective x) (h : H) :
    (∑ r : Row J K L, finrank ℝ (cell x r (Sum.inr h))) =
      Fintype.card J + Fintype.card K * 2 := by
  have a (j : J) : finrank ℝ (cell x (.inl (β := K ⊕ L) j) (.inr h)) = 1 := by
    rw [unused_col, finrank_span_singleton (line_ne_zero _)]
  have b (k : K) : finrank ℝ (cell x (.inr (.inl (β := L) k)) (.inr h)) = 2 := by
    rw [paired x hx, full_cell]
  have c (l : L) : finrank ℝ (cell x (.inr (.inr l)) (.inr h)) = 0 := by
    rw [unused_both, finrank_bot]
  simp [Row, Fintype.sum_sum_type, a, b, c]

private theorem tangentSum_pi (x : Label J K → ℝ) :
    tangentSum x = Submodule.pi Set.univ
      (fun z : Col J K H × Row J K L => cell x z.2 z.1) := by
  classical
  unfold tangentSum
  exact Submodule.iSup_map_single (p := fun z : Col J K H × Row J K L => cell x z.2 z.1)

/-- Exact debit for an arbitrary number of repeated rows.  The nominal rank
is l(P+Q), and exactly l · card K dimensions are lost. -/
theorem tangentSum_rank (x : Label J K → ℝ) (hx : Function.Injective x) :
    finrank ℝ (tangentSum (L := L) (H := H) x) +
      Fintype.card (Label J K) * Fintype.card K =
    Fintype.card (Label J K) * (Fintype.card (Row J K L) + Fintype.card (Col J K H)) := by
  classical
  let f (i : Col J K H × Row J K L) := cell x i.2 i.1
  have hpi : tangentSum x = Submodule.pi Set.univ f := tangentSum_pi x
  rw [hpi, (piEquiv f).finrank_eq, Module.finrank_pi_fintype, Fintype.sum_prod_type]
  dsimp only [f]
  rw [Fintype.sum_sum_type]
  simp only [occupied_count x hx, unused_count x hx, Finset.sum_const, Finset.card_univ,
    smul_eq_mul]
  simp only [Row, Col, Label, Fintype.card_sum, Fintype.card_prod, Fintype.card_bool]
  ring

end Pencil

section Transfer

variable {ι : Type} [DecidableEq ι]

/-- A binary entry at a fixed row and column, placed in one coefficient slot. -/
def atSlot (i : ι) : Binary →ₗ[ℝ] (ι → Binary) :=
  LinearMap.single ℝ (fun _ => Binary) i

/-- Coefficient e_i + t e_j applied to a binary entry. -/
def lift (i j : ι) (t : ℝ) (v : Binary) : ι → Binary := atSlot i v + t • atSlot j v

/-- The coefficients in a binary interpolation are both nonzero. -/
theorem interpolate {a b c : ℝ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ x z : ℝ, x ≠ 0 ∧ z ≠ 0 ∧ line c = x • line a + z • line b := by
  refine ⟨(b-c)/(b-a), (c-a)/(b-a), div_ne_zero (sub_ne_zero.mpr hbc)
    (sub_ne_zero.mpr hab.symm), div_ne_zero (sub_ne_zero.mpr hac.symm)
    (sub_ne_zero.mpr hab.symm), ?_⟩
  have h := sub_ne_zero.mpr hab.symm
  ext <;> simp [line] <;> field_simp <;> ring

/-- At an unpaired column the divided vector is polynomial, with constant
coefficient in its own designated destination j. -/
theorem unpaired_transfer (i j k : ι) (t x z : ℝ) (a b c : Binary)
    (h : c = x • a + z • b) :
    lift i j t c - x • atSlot i a - z • lift i k (t^2) b =
      t • (atSlot j c - t • z • atSlot k b) := by
  rw [h]
  simp only [lift, map_add, map_smul]
  module

/-- For the first column of one pair, evaluated at the row of another pair. -/
theorem first_transfer (i k : ι) (t x z : ℝ) (a b c : Binary)
    (h : c = x • a + z • b) :
    atSlot i c - x • atSlot i a - z • lift i k (t^2) b =
      t^2 • (-z) • atSlot k b := by
  rw [h]
  simp only [lift, map_add, map_smul]
  module

/-- For the second column of one pair, evaluated at the row of another pair. -/
theorem second_transfer (i k : ι) (t x z : ℝ) (a b c : Binary)
    (h : c = x • a + z • b) :
    lift i k (t^2) c - x • atSlot i a - z • lift i k (t^2) b =
      t^2 • x • atSlot k a := by
  rw [h]
  simp only [lift, map_add, map_smul]
  module

/-- The other centre direction at a paired column is transferred exactly. -/
theorem own_transfer (i k : ι) (t : ℝ) (a : Binary) :
    lift i k (t^2) a - atSlot i a = t^2 • atSlot k a := by
  simp [lift]

end Transfer

open Filter Topology

section Limits

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Vectors admitting continuous lifts in the varying subspaces for t ≠ 0. -/
def limits (V : ℝ → Submodule ℝ E) : Submodule ℝ E where
  carrier := {x | ∃ f : ℝ → E, Continuous f ∧ f 0 = x ∧ ∀ t, t ≠ 0 → f t ∈ V t}
  zero_mem' := ⟨fun _ => 0, continuous_const, rfl, fun t _ => (V t).zero_mem⟩
  add_mem' := by
    rintro a b ⟨f,hf,rfl,hf'⟩ ⟨g,hg,rfl,hg'⟩
    exact ⟨fun t => f t + g t, hf.add hg, rfl,
      fun t ht => (V t).add_mem (hf' t ht) (hg' t ht)⟩
  smul_mem' := by
    rintro a b ⟨f,hf,rfl,hf'⟩
    exact ⟨fun t => a • f t, continuous_const.smul hf, rfl,
      fun t ht => (V t).smul_mem a (hf' t ht)⟩

theorem constant_limit {V : ℝ → Submodule ℝ E} {v : E}
    (h : ∀ t : ℝ, t ≠ 0 → v ∈ V t) : v ∈ limits V :=
  ⟨fun _ => v, continuous_const, rfl, h⟩

/-- The limiting vectors may be tested independently. Their joint rank gives
a lower bound at all sufficiently small nonzero parameters. -/
theorem limits_rank [FiniteDimensional ℝ E] (V : ℝ → Submodule ℝ E) :
    ∀ᶠ t : ℝ in 𝓝[≠] 0, finrank ℝ (limits V) ≤ finrank ℝ (V t) := by
  let L := limits V
  let e := Module.finBasis ℝ L
  have h (j : Fin (finrank ℝ L)) :
      ∃ f : ℝ → E, Continuous f ∧ f 0 = e j ∧ ∀ t, t ≠ 0 → f t ∈ V t :=
    (e j).property
  choose f hf hz hv using h
  have ht : Tendsto (fun t j => f j t) (𝓝[≠] 0) (𝓝 (L.subtype ∘ e)) := by
    apply tendsto_pi_nhds.mpr
    intro j
    change Tendsto (f j) _ (𝓝 (e j).val)
    rw [← hz j]
    exact (hf j).continuousAt.continuousWithinAt
  have hi := e.linearIndependent.map' L.subtype (LinearMap.ker_eq_bot.mpr L.injective_subtype)
  have hn : ∀ᶠ t : ℝ in 𝓝[≠] 0, t ≠ 0 := self_mem_nhdsWithin
  filter_upwards [hn, ht.eventually hi.eventually] with t hne hind
  let u : Fin (finrank ℝ L) → V t := fun j => ⟨f j t, hv j t hne⟩
  have hu : LinearIndependent ℝ u := LinearIndependent.of_comp (V t).subtype hind
  simpa only [Fintype.card_fin] using hu.fintype_card_le_finrank

end Limits

section Credits

variable {ι : Type} [DecidableEq ι] [Fintype ι]
variable {V : ℝ → Submodule ℝ (ι → Binary)} {i j k : ι} {a b c : ℝ}

theorem unpaired_credit (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : ∀ t, atSlot i (line a) ∈ V t)
    (hb : ∀ t, lift i k (t^2) (line b) ∈ V t)
    (hc : ∀ t, lift i j t (line c) ∈ V t) :
    atSlot j (line c) ∈ limits V := by
  obtain ⟨x,z,_,_,h⟩ := interpolate hab hac hbc
  refine ⟨fun t => atSlot j (line c) - t • z • atSlot k (line b),
    continuous_const.sub (continuous_id.smul continuous_const), by simp, ?_⟩
  intro t ht
  apply ((V t).smul_mem_iff ht).mp
  rw [← unpaired_transfer i j k t x z _ _ _ h]
  exact (V t).sub_mem ((V t).sub_mem (hc t) ((V t).smul_mem x (ha t)))
    ((V t).smul_mem z (hb t))

theorem first_credit (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : ∀ t, atSlot i (line a) ∈ V t)
    (hb : ∀ t, lift i k (t^2) (line b) ∈ V t)
    (hc : ∀ t, atSlot i (line c) ∈ V t) :
    atSlot k (line b) ∈ limits V := by
  obtain ⟨x,z,_,hz,h⟩ := interpolate hab hac hbc
  apply constant_limit
  intro t ht
  apply ((V t).smul_mem_iff (neg_ne_zero.mpr hz)).mp
  apply ((V t).smul_mem_iff (pow_ne_zero 2 ht)).mp
  rw [← first_transfer i k t x z _ _ _ h]
  exact (V t).sub_mem ((V t).sub_mem (hc t) ((V t).smul_mem x (ha t)))
    ((V t).smul_mem z (hb t))

theorem second_credit (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : ∀ t, atSlot i (line a) ∈ V t)
    (hb : ∀ t, lift i k (t^2) (line b) ∈ V t)
    (hc : ∀ t, lift i k (t^2) (line c) ∈ V t) :
    atSlot k (line a) ∈ limits V := by
  obtain ⟨x,z,hx,_,h⟩ := interpolate hab hac hbc
  apply constant_limit
  intro t ht
  apply ((V t).smul_mem_iff hx).mp
  apply ((V t).smul_mem_iff (pow_ne_zero 2 ht)).mp
  rw [← second_transfer i k t x z _ _ _ h]
  exact (V t).sub_mem ((V t).sub_mem (hc t) ((V t).smul_mem x (ha t)))
    ((V t).smul_mem z (hb t))

theorem own_credit (ha : ∀ t, atSlot i (line a) ∈ V t)
    (hb : ∀ t, lift i k (t^2) (line a) ∈ V t) :
    atSlot k (line a) ∈ limits V := by
  apply constant_limit
  intro t ht
  apply ((V t).smul_mem_iff (pow_ne_zero 2 ht)).mp
  rw [← own_transfer]
  exact (V t).sub_mem (hb t) (ha t)

end Credits

section Donor
variable {J K L H ι : Type} [DecidableEq ι]

/-- Each member of a row pair uses the quadratic perturbation towards slot k
or the fixed slot i. Every other label may choose its own target. -/
def coefficient (i k : ι) (ρ : J → ι) (t : ℝ) : Label J K → Binary → (ι → Binary)
  | .inl s => lift i (ρ s) t
  | .inr (_,false) => atSlot i
  | .inr (_,true) => lift i k (t^2)

/-- Tangent generators at one matrix cell with the coefficient mode. -/
def liftedCell (x : Label J K → ℝ) (i k : ι) (ρ : J → ι)
    (u : Row J K L) (v : Col J K H) (t : ℝ) : Submodule ℝ (ι → Binary) :=
  Submodule.span ℝ {g | ∃ s : Label J K,
    ((row s = u ∧ Sum.inl s = v) ∧
      ((∃ b, g = coefficient i k ρ t s b) ∨ (∃ j, g = atSlot j (line (x s))))) ∨
    ((row s = u ∨ Sum.inl s = v) ∧ g = coefficient i k ρ t s (line (x s)))}

theorem strip_entry (x : Label J K → ℝ) (i k : ι) (ρ : J → ι)
    {u : Row J K L} {v : Col J K H} {s : Label J K}
    (h : row s = u ∨ Sum.inl s = v) (t : ℝ) :
    coefficient i k ρ t s (line (x s)) ∈ liftedCell x i k ρ u v t :=
  Submodule.subset_span ⟨s, .inr ⟨h,rfl⟩⟩

variable [Fintype ι]

theorem retain (x : Label J K → ℝ) (i k : ι) (ρ : J → ι)
    (u : Row J K L) (v : Col J K H) :
    (cell x u v).map (atSlot i) ≤ limits (liftedCell x i k ρ u v) := by
  apply Submodule.map_le_iff_le_comap.mpr
  apply Submodule.span_le.mpr
  rintro w ⟨s,h⟩
  change atSlot i w ∈ limits (liftedCell x i k ρ u v)
  refine ⟨fun t => coefficient i k ρ t s w, ?_, ?_, ?_⟩
  · rcases s with j | ⟨q,(_|_)⟩ <;> simp only [coefficient, lift] <;> fun_prop
  · rcases s with j | ⟨q,(_|_)⟩ <;> simp [coefficient,lift]
  · intro t _
    rcases h with h | ⟨h,rfl⟩
    · exact Submodule.subset_span ⟨s, .inl ⟨h,.inl ⟨w,rfl⟩⟩⟩
    · exact strip_entry x i k ρ h t

/-- Each paired row in each occupied column delivers a new binary line
outside the donor slot. At a centre its slope differs from the centre's. -/
theorem delivery (x : Label J K → ℝ) (hx : Function.Injective x) (i k : ι)
    (ρ : J → ι) (hik : i ≠ k) (hiρ : ∀ s, i ≠ ρ s)
    (q : K) (s : Label J K) :
    ∃ (j : ι) (b : ℝ), i ≠ j ∧
      atSlot j (line b) ∈ limits (liftedCell x i k ρ (.inr (.inl (β := L) q))
        (Sum.inl (β := H) s)) ∧
      (row (L := L) s = .inr (.inl q) → b ≠ x s) := by
  let V := liftedCell x i k ρ (.inr (.inl (β := L) q)) (Sum.inl (β := H) s)
  let a : Label J K := .inr (q,false)
  let b : Label J K := .inr (q,true)
  have hab : x a ≠ x b := fun h => by simpa [a,b] using hx h
  have ha (t : ℝ) : atSlot i (line (x a)) ∈ V t :=
    strip_entry x i k ρ (s := a) (Or.inl rfl) t
  have hb (t : ℝ) : lift i k (t^2) (line (x b)) ∈ V t :=
    strip_entry x i k ρ (s := b) (Or.inl rfl) t
  have hs (t : ℝ) : coefficient i k ρ t s (line (x s)) ∈ V t :=
    strip_entry x i k ρ (s := s) (Or.inr rfl) t
  by_cases ha' : s = a
  · have h (t : ℝ) : atSlot i (line (x b)) ∈ V t :=
      Submodule.subset_span ⟨a, .inl ⟨⟨rfl, congrArg Sum.inl ha'.symm⟩, .inl ⟨_,rfl⟩⟩⟩
    exact ⟨k,x b,hik, own_credit h hb, fun _ => ha' ▸ hab.symm⟩
  by_cases hb' : s = b
  · have h (t : ℝ) : lift i k (t^2) (line (x a)) ∈ V t :=
      Submodule.subset_span ⟨b, .inl ⟨⟨rfl, congrArg Sum.inl hb'.symm⟩, .inl ⟨_,rfl⟩⟩⟩
    exact ⟨k,x a,hik, own_credit ha h, fun _ => hb' ▸ hab⟩
  have hac : x a ≠ x s := fun he => ha' (hx he).symm
  have hbc : x b ≠ x s := fun he => hb' (hx he).symm
  rcases s with j | ⟨q',(_|_)⟩
  · exact ⟨ρ j,_,hiρ j, unpaired_credit hab hac hbc ha hb hs, by simp [row]⟩
  · exact ⟨k,_,hik, first_credit hab hac hbc ha hb hs, fun _ => hbc⟩
  · exact ⟨k,_,hik, second_credit hab hac hbc ha hb hs, fun _ => hac⟩


private def centreMap (i : ι) (a : ℝ) : ((ι → ℝ) × ℝ) →ₗ[ℝ] (ι → Binary) where
  toFun z := (fun j => z.1 j • line a) + atSlot i (0, z.2)
  map_add' := by
    rintro ⟨f,u⟩ ⟨g,v⟩
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_smul]
    rw [show ((0,u+v) : Binary) = (0,u) + (0,v) by simp, map_add]
    ext j <;> simp <;> ring
  map_smul' := by
    rintro r ⟨f,u⟩
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, RingHom.id_apply]
    rw [show ((0,r • u) : Binary) = r • (0,u) by simp, map_smul]
    ext j <;> simp <;> ring

omit [Fintype ι] in
private theorem centreMap_inj (i : ι) (a : ℝ) :
    Function.Injective (centreMap i a) := by
  rintro ⟨f,u⟩ ⟨g,v⟩ e
  have fg : f = g := by
    funext j
    have h := congrArg Prod.fst (congrFun e j)
    by_cases hij : j = i <;> simpa [centreMap,line,atSlot,Pi.single_apply,hij] using h
  subst g
  have uv : u = v := by
    have h := congrArg Prod.snd (congrFun e i)
    simpa [centreMap,line,atSlot] using h
  rw [uv]

omit [Fintype ι] in
private theorem centreMap_notin {i j : ι} {a b : ℝ} (hij : i ≠ j) (hab : b ≠ a) :
    atSlot j (line b) ∉ (centreMap i a).range := by
  rintro ⟨⟨f,t⟩,e⟩
  have h := congrFun e j
  have h₁ : f j = 1 := by
    simpa [centreMap,line,atSlot,Pi.single_apply,hij.symm] using congrArg Prod.fst h
  apply hab
  simpa [centreMap,line,atSlot,Pi.single_apply,hij.symm,h₁] using congrArg Prod.snd h.symm

omit [Fintype ι] in
private theorem atSlot_inj (i : ι) : Function.Injective (atSlot i) := by
  intro x y e
  simpa [atSlot] using congrFun e i

private theorem base_centre (x : Label J K → ℝ) (hx : Function.Injective x) (i k : ι)
    (ρ : J → ι) (s : Label J K) :
    (centreMap i (x s)).range ≤
      limits (liftedCell x i k ρ (row (L := L) s) (Sum.inl (β := H) s)) := by
  let V := liftedCell x i k ρ (row (L := L) s) (Sum.inl (β := H) s)
  have h₁ (j : ι) : atSlot j (line (x s)) ∈ limits V := by
    apply constant_limit
    intro t _
    exact Submodule.subset_span ⟨s,.inl ⟨⟨rfl,rfl⟩,.inr ⟨j,rfl⟩⟩⟩
  rintro _ ⟨⟨f,t⟩,rfl⟩
  apply (limits V).add_mem
  · have e : (fun j => f j • line (x s)) = ∑ j : ι, f j • atSlot j (line (x s)) := by
      simpa only [atSlot, LinearMap.single_apply, Pi.single_smul] using
        (Finset.univ_sum_single (M := fun _ : ι => Binary) (fun j => f j • line (x s))).symm
    rw [e]
    exact (limits V).sum_mem fun j _ => (limits V).smul_mem _ (h₁ j)
  · apply retain
    refine ⟨(0,t), ?_, rfl⟩
    rw [occupied x hx]
    trivial

private theorem base_centre_rank (i : ι) (a : ℝ) :
    finrank ℝ (centreMap i a).range = Fintype.card ι + 1 := by
  rw [LinearMap.finrank_range_of_inj (centreMap_inj i a)]
  simp [Module.finrank_prod]

omit [Fintype ι] in
private theorem atSlot_rank (i : ι) (W : Submodule ℝ Binary) :
    finrank ℝ (W.map (atSlot i)) = finrank ℝ W := by
  rw [← LinearMap.range_domRestrict]
  apply LinearMap.finrank_range_of_inj
  exact (atSlot_inj i).comp W.injective_subtype


def pairedRow : Row J K L → ℕ
  | .inr (.inl _) => 1
  | _ => 0

variable [DecidableEq J] [DecidableEq K] [DecidableEq L]

def bonus (n : ℕ) (u : Row J K L) : Col J K H → ℕ
  | .inr _ => 0
  | .inl s => (if row s = u then n - 1 else 0) + pairedRow u

theorem liftedCell_bound (x : Label J K → ℝ) (hx : Function.Injective x) (i k : ι)
    (ρ : J → ι) (hik : i ≠ k) (hiρ : ∀ s, i ≠ ρ s)
    (u : Row J K L) (v : Col J K H) :
    finrank ℝ (cell x u v) + bonus (Fintype.card ι) u v ≤
      finrank ℝ (limits (liftedCell x i k ρ u v)) := by
  have base := retain x i k ρ u v
  have old := Submodule.finrank_mono base
  rw [atSlot_rank] at old
  rcases v with s | h
  · simp only [bonus]
    by_cases e : row s = u
    · rw [ite_eq_left e, ← e, occupied x hx, full_cell]
      have oldC := base_centre (L := L) (H := H) x hx i k ρ s
      have lower := Submodule.finrank_mono oldC
      rw [base_centre_rank] at lower
      have pos : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i⟩
      rcases s with j | ⟨q,b⟩
      · simp only [row, pairedRow] at *
        omega
      · obtain ⟨j,c,hij,hm,hn⟩ := delivery (L := L) (H := H) x hx i k ρ hik hiρ q (.inr (q,b))
        have bigger := Submodule.finrank_lt_finrank_of_lt
          (lt_of_le_not_ge oldC (fun h => centreMap_notin hij (hn rfl) (h hm)))
        rw [base_centre_rank] at bigger
        simp only [row, pairedRow] at *
        omega
    · rw [ite_eq_right e,zero_add]
      rcases u with j | q | l
      · exact old
      · obtain ⟨j,c,hij,hm,_⟩ := delivery (L := L) (H := H) x hx i k ρ hik hiρ q s
        have notin : atSlot j (line c) ∉ (cell x (.inr (.inl (β := L) q))
            (.inl (β := H) s)).map (atSlot i) := by
          rintro ⟨y,_,he⟩
          exact line_ne_zero c (by simpa [atSlot,Pi.single_apply,hij.symm] using
            (congrFun he j).symm)
        have bigger := Submodule.finrank_lt_finrank_of_lt
          (lt_of_le_not_ge base (fun h => notin (h hm)))
        rw [atSlot_rank] at bigger
        exact bigger
      · exact old
  · exact old

variable [Fintype J] [Fintype K] [Fintype L] [Fintype H]

private theorem bonus_sum (n : ℕ) :
    (∑ i : Col J K H × Row J K L, bonus n i.2 i.1) =
      Fintype.card (Label J K) * (n - 1 + Fintype.card K) := by
  have hr : (∑ u : Row J K L, pairedRow u) = Fintype.card K := by
    simp [Row, Fintype.sum_sum_type, pairedRow]
  rw [Fintype.sum_prod_type, Fintype.sum_sum_type]
  simp [bonus, Finset.sum_add_distrib, hr]

def donor (x : Label J K → ℝ) (i k : ι) (ρ : J → ι) (t : ℝ) :
    Submodule ℝ ((Col J K H × Row J K L) → ι → Binary) :=
  Submodule.pi Set.univ (fun z => liftedCell x i k ρ z.2 z.1 t)

/-- In the fourth mode each ordinary label may be sent to a separate slot,
while all paired labels share slot k. For a single sender, the perturbed
four-mode tangent sum contains at least l(P+Q+n-1) independent vectors. -/
theorem donor_rank (x : Label J K → ℝ) (hx : Function.Injective x) (i k : ι)
    (ρ : J → ι) (hik : i ≠ k) (hiρ : ∀ s, i ≠ ρ s) :
    ∀ᶠ t : ℝ in 𝓝[≠] 0,
      Fintype.card (Label J K) *
        (Fintype.card (Row J K L) + Fintype.card (Col J K H) + (Fintype.card ι - 1)) ≤
        finrank ℝ (donor (L := L) (H := H) x i k ρ t) := by
  let B := Col J K H × Row J K L
  have every : ∀ᶠ t : ℝ in 𝓝[≠] 0, ∀ z : B,
      finrank ℝ (cell x z.2 z.1) + bonus (Fintype.card ι) z.2 z.1 ≤
        finrank ℝ (liftedCell x i k ρ z.2 z.1 t) := by
    apply Filter.eventually_all.mpr
    intro z
    filter_upwards [limits_rank (liftedCell x i k ρ z.2 z.1)] with t ht
    exact le_trans (liftedCell_bound x hx i k ρ hik hiρ z.2 z.1) ht
  filter_upwards [every] with t ht
  have sum := Finset.sum_le_sum (s := Finset.univ) (fun z _ => ht z)
  rw [Finset.sum_add_distrib, bonus_sum] at sum
  have he := tangentSum_rank (H := H) (L := L) x hx
  let f (z : B) := cell x z.2 z.1
  have hpi : tangentSum x = Submodule.pi Set.univ f := tangentSum_pi x
  rw [hpi, (piEquiv f).finrank_eq, Module.finrank_pi_fintype] at he
  unfold donor
  rw [(piEquiv _).finrank_eq, Module.finrank_pi_fintype]
  apply le_of_eq_of_le _ sum
  dsimp [f] at he
  rw [mul_add, ← he, mul_add]
  ac_rfl

end Donor
end
end TR05.Rows
