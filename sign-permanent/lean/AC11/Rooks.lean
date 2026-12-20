module
public import Mathlib.Data.Nat.Choose.Factorization
public import Mathlib.LinearAlgebra.Matrix.Permanent
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section
/-! Integer permanents and the weighted rook expansion.
Each partial injection occurs equally often as the restriction of a permutation. -/
namespace AC11
open Finset Equiv
noncomputable section
variable {n : ℕ}

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℤ

def Sign (A : Mat n) : Prop := ∀ i j, A i j = 1 ∨ A i j = -1

def per (A : Mat n) : ℤ := ∑ σ : Perm (Fin n), ∏ i, A i (σ i)

theorem per_eq_permanent (A : Mat n) : per A = A.permanent :=
  Matrix.permanent_transpose A

def level (n : ℕ) := Nat.log 2 (n+1)
def expQ (n : ℕ) := n - level n
def q (n : ℕ) : ℤ := 2 ^ expQ n
def positiveValues (n : ℕ) : Set ℤ :=
  {z | 0 < z ∧ ∃ A : Mat n, Sign A ∧ per A = z}

/-- AC-11 as an unrestricted proposition. -/
def Krauter : Prop := ∀ n : ℕ, 1 ≤ n → IsLeast (positiveValues n) (q n)

def board (B : Mat n) : Mat n := Matrix.of fun i j => 1 + (-2) * B i j

def negatives (A : Mat n) : Mat n := Matrix.of fun i j => if A i j = -1 then 1 else 0

theorem recover {A : Mat n} (h : Sign A) : board (negatives A) = A := by
  ext i j
  rcases h i j with e | e <;> simp [board, negatives, e]

def restrictRows (s : Finset (Fin n)) (σ : Perm (Fin n)) : ↥s ↪ Fin n :=
  ⟨fun i => σ i, fun _ _ h => Subtype.ext (σ.injective h)⟩

def extensions (s : Finset (Fin n)) (e : ↥s ↪ Fin n) : Finset (Perm (Fin n)) :=
  univ.filter fun σ => restrictRows s σ = e

theorem same_count (s : Finset (Fin n)) (e f : ↥s ↪ Fin n) :
    (extensions s e).card = (extensions s f).card := by
  obtain ⟨π,hπ⟩ := Perm.exists_extending_pair e f e.injective f.injective
  have h (σ : Perm (Fin n)) : restrictRows s σ = e ↔ restrictRows s (π * σ) = f := by
    constructor
    · intro he
      apply Function.Embedding.ext; intro i
      change π (restrictRows s σ i) = _
      rw [he, hπ]
    · intro hf
      apply Function.Embedding.ext; intro i
      apply π.injective
      rw [hπ, ← hf]
      rfl
  apply card_bij' (fun σ _ => π * σ) (fun τ _ => π⁻¹ * τ)
  · intro σ hs
    exact mem_filter.mpr ⟨mem_univ _, (h σ).mp (mem_filter.mp hs).2⟩
  · intro τ ht
    refine mem_filter.mpr ⟨mem_univ _, (h _).mpr ?_⟩
    simpa using (mem_filter.mp ht).2
  · intros; simp
  · intros; simp

theorem count_extensions (s : Finset (Fin n)) (e : ↥s ↪ Fin n) :
    (extensions s e).card = (n-s.card).factorial := by
  have hs : s.card ≤ n := by simpa using card_le_univ s
  have ha : (extensions s e).card * n.descFactorial s.card = n.factorial := by
    have h := sum_fiberwise univ (restrictRows s) (fun _ => (1 : ℕ))
    have hc (f : ↥s ↪ Fin n) :
        (univ.filter fun σ => restrictRows s σ = f).card = (extensions s e).card :=
      same_count s f e
    simpa [hc, Fintype.card_perm, Fintype.card_embedding_eq, Nat.mul_comm] using h
  have hpos : 0 < n.descFactorial s.card := by
    by_contra! hc
    have hz := Nat.eq_zero_of_le_zero hc
    rw [hz,mul_zero] at ha
    exact n.factorial_ne_zero ha.symm
  exact Nat.mul_right_cancel hpos (ha.trans (Nat.factorial_mul_descFactorial hs).symm)

def weight (B : Mat n) (s : Finset (Fin n)) (e : ↥s ↪ Fin n) : ℤ :=
  ∏ i : ↥s, B i (e i)

def rowRooks (B : Mat n) (s : Finset (Fin n)) : ℤ :=
  ∑ e : ↥s ↪ Fin n, weight B s e

def rooks (B : Mat n) (k : ℕ) : ℤ :=
  ∑ s : Finset (Fin n) with s.card = k, rowRooks B s

theorem restricted_sum (B : Mat n) (s : Finset (Fin n)) :
    (∑ σ : Perm (Fin n), ∏ i ∈ s, B i (σ i)) =
    ( (n-s.card).factorial : ℤ) * rowRooks B s := by
  rw [← sum_fiberwise univ (restrictRows s), rowRooks, mul_sum]
  apply sum_congr rfl
  intro e _
  calc
    _ = ∑ _σ ∈ extensions s e, weight B s e := by
        apply sum_congr rfl
        intro σ h
        rw [← (mem_filter.mp h).2]
        exact s.prod_subtype (p := fun x => x ∈ s) (fun _ => Iff.rfl) (fun i => B i (σ i))
    _ = _ := by rw [sum_const, nsmul_eq_mul, count_extensions]

def coeff (n k : ℕ) : ℤ := (-2)^k * (n-k).factorial

theorem rook_rows (B : Mat n) :
    per (board B) = ∑ s : Finset (Fin n), coeff n s.card * rowRooks B s := by
  simp only [per, board, Matrix.of_apply, prod_one_add, powerset_univ]
  rw [sum_comm]
  apply sum_congr rfl
  intro s _
  simp only [prod_mul_distrib, prod_const, ← mul_sum, restricted_sum, coeff, mul_assoc]

theorem rook_formula (B : Mat n) :
    per (board B) = ∑ k ∈ range (n+1), (-2 : ℤ)^k * (n-k).factorial * rooks B k := by
  have h : ∀ s ∈ (univ : Finset (Finset (Fin n))), s.card ∈ range (n+1) := by
    intro s _
    simpa [mem_range, Nat.lt_succ_iff] using s.card_le_univ
  rw [rook_rows, ← sum_fiberwise_of_maps_to (g := Finset.card) h]
  apply sum_congr rfl
  intro k _
  rw [rooks, mul_sum]
  apply sum_congr rfl
  intro s hs
  rw [coeff, (mem_filter.mp hs).2]

theorem rook_count (B : Mat n) (hb : ∀ i j, B i j = 0 ∨ B i j = 1)
    (s : Finset (Fin n)) :
    rowRooks B s = ((univ.filter fun e : ↥s ↪ Fin n => ∀ i : ↥s, B i (e i) = 1).card : ℤ) := by
  rw [rowRooks, ← sum_boole]
  apply sum_congr rfl
  intro e _
  split
  · next h => exact prod_eq_one (fun i _ => h i)
  · next h =>
      obtain ⟨i,hi⟩ := not_forall.mp h
      exact prod_eq_zero (mem_univ i) ((hb _ _).resolve_right hi)

end
end AC11
