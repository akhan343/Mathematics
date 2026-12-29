module
public import TR31.Grid
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Data.Nat.ChineseRemainder
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# A prescribed integer specialization attaining the generic rank

Combine every grid point by simultaneous congruences. The modulus assigned
to each point is a prime exceeding the Leibniz bound on every minor of the
specified order. The construction is for explicitness and termination.
The smaller numerical witnesses elsewhere are more efficient.
-/

@[expose] public section
noncomputable section
namespace TR31.Integral
open scoped Function
variable {p N s k : ℕ}

theorem det_bound {n B : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (h : ∀ i j, |A i j| ≤ (B : ℤ)) :
    |A.det| ≤ ((n.factorial * B^n : ℕ) : ℤ) := by
  rw [Matrix.det_apply']
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  refine le_trans (b := ∑ _ : Equiv.Perm (Fin n), (B : ℤ)^n) ?_ ?_
  · apply Finset.sum_le_sum
    intro π _
    have hs : |((Equiv.Perm.sign π : ℤˣ) : ℤ)| = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign π) with e|e <;> simp [e]
    simp only [Int.cast_id, abs_mul, hs, one_mul, Finset.abs_prod]
    simpa using Finset.prod_le_prod₀ (s:=Finset.univ)
      (fun i _ => abs_nonneg (A (π i) i)) (fun i _ => h (π i) i)
  · simp [Fintype.card_perm]

def base (p N : ℕ) := (N-1)*(p-1)+1
def bound (p N k : ℕ) := k.factorial * (p.factorial * (base p N)^p)^k
def point (x : GridPoint p N s) : Param p N s → ℤ := fun j => (x j).val

def minor (x : Param p N s → ℤ) (r : Fin k → Rows p N) (c : Fin k → Param p N s) : ℤ :=
  ((tangentMatrix x).submatrix r c).det

theorem minor_bound (x : GridPoint p N s) (r : Fin k → Rows p N)
    (c : Fin k → Param p N s) : |minor (point x) r c| ≤ (bound p N k : ℤ) := by
  apply det_bound
  intro i j
  apply det_bound
  intro a b
  by_cases e : b=(c j).2.2
  · subst b
    simp only [Matrix.updateCol_self]
    split <;> simp [base] <;> positivity
  · rw [Matrix.updateCol_ne e]
    simp only [minorMatrix,Matrix.of_apply,point, Nat.abs_cast]
    exact_mod_cast (show _ ≤ base p N from (x _).isLt.le)

def position (p N s : ℕ) : Param p N s ≃ Fin (s*(N*p)) :=
  ((Equiv.refl _).prodCongr finProdFinEquiv).trans finProdFinEquiv

def index (x : GridPoint p N s) : ℕ :=
  (finFunctionFinEquiv (x ∘ (position p N s).symm)).val

theorem index_inj : Function.Injective (@index p N s) := by
  intro x y h
  have e := finFunctionFinEquiv.injective (Fin.ext h :
    finFunctionFinEquiv (x ∘ (position p N s).symm) =
    finFunctionFinEquiv (y ∘ (position p N s).symm))
  funext t
  simpa using congrFun e (position p N s t)

def modulus (k : ℕ) (x : GridPoint p N s) :=
  Nat.nth Nat.Prime (bound p N k + index x)

lemma coprime (p N s k : ℕ) : Set.Pairwise {x : GridPoint p N s | x ∈ Finset.univ}
    (fun x y => Nat.Coprime (modulus k x) (modulus k y)) := by
  intro x _ y _ e
  apply (Nat.coprime_primes (Nat.prime_nth_prime _) (Nat.prime_nth_prime _)).mpr
  intro h
  exact e (index_inj (Nat.add_left_cancel (Nat.nth_injective Nat.infinite_setOfPred_prime h)))

/-- Every entry is the least simultaneous nonnegative residue. -/
def entry (k : ℕ) (j : Param p N s) :=
  Nat.chineseRemainderOfFinset (fun x : GridPoint p N s => (x j).val)
    (modulus k) Finset.univ (fun _ _ => (Nat.prime_nth_prime _).ne_zero) (coprime p N s k)

def frames (p N s k : ℕ) : Param p N s → ℤ := fun j => (entry k j).val

theorem preserved (x : GridPoint p N s) (r : Fin k → Rows p N)
    (c : Fin k → Param p N s) (h : minor (point x) r c ≠ 0) :
    minor (frames p N s k) r c ≠ 0 := by
  let m := modulus k x
  let f := Int.castRingHom (ZMod m)
  have e : f ∘ frames p N s k = f ∘ point x := by
    funext j
    simp only [Function.comp_apply, frames, point, f, Int.coe_castRingHom, Int.cast_natCast]
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr ((entry k j).property x (Finset.mem_univ x))
  have ec : f (minor (frames p N s k) r c) = f (minor (point x) r c) := by
    rw [minor,minor,f.map_det_submatrix,f.map_det_submatrix,map_tangentMatrix,map_tangentMatrix,e]
  intro hz
  rw [hz,map_zero] at ec
  have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mp ec.symm
  have hm : bound p N k < m := by
    unfold m modulus
    have := Nat.add_two_le_nth_prime (bound p N k + index x)
    omega
  have hh : (m : ℤ) ≤ |minor (point x) r c| :=
    Int.le_of_dvd (abs_pos.mpr h) ((dvd_abs _ _).mpr hd)
  have := minor_bound x r c
  omega

theorem witness (p N s k : ℕ) (h : secRank p N s = k) :
    ∃ (r : Fin k → Rows p N) (c : Fin k → Param p N s), minor (frames p N s k) r c ≠ 0 := by
  obtain ⟨x,hx⟩ := exists_grid_rank_eq p N s
  have he : ((tangentMatrix (point x)).map (Int.castRingHom ℂ)).rank = k := by
    rw [map_tangentMatrix]
    simpa [Function.comp_def,point] using hx.trans h
  obtain ⟨r,c,hc⟩ := exists_minor_of_rank ((tangentMatrix (point x)).map (Int.castRingHom ℂ))
  rw [← RingHom.map_det_submatrix] at hc
  have h' : minor (point x) r c ≠ 0 := by
    intro z
    unfold minor at z
    exact hc (by rw [z, map_zero])
  clear h
  subst k
  exact ⟨r,c,preserved x r c h'⟩

#print axioms det_bound
#print axioms preserved
#print axioms witness
end TR31.Integral
