module
public import SP03.DiagonalNear

/-! Restrict a generic central certificate to a polynomial pencil.
Clearing all denominators and the largest common power at zero leaves
a nonzero polynomial even when the unnormalized relation specializes to zero. -/
@[expose] public section
noncomputable section
namespace SP03.Series
open Polynomial
variable {m r d : ℕ}

abbrev CurveEquation (d : ℕ) := Fin (d+1) → Polynomial ℂ

def obeys (U : ℂ → ComplexMat m) (r : ℕ) (A : CurveEquation d) :=
  ∀ t : ℂ, t ≠ 0 → AlgebraicIndependent ℚ (flat (U t)) →
    ∀ z : Centre (U t) r, (∑ i, (A i).eval t * (value (U t) z.val)^i.val) = 0

theorem remove_power {U : ℂ → ComplexMat m} {A : CurveEquation d} (h : obeys U r A)
    (j : Fin (d+1)) (n : A j ≠ 0) :
    ∃ B : CurveEquation d, obeys U r B ∧ ∃ i, (B i).eval 0 ≠ 0 := by
  suffices ∀ k (A : CurveEquation d), (A j).natDegree ≤ k → obeys U r A → A j ≠ 0 →
      ∃ B : CurveEquation d, obeys U r B ∧ ∃ i, (B i).eval 0 ≠ 0 from this _ A le_rfl h n
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro A b e l
    by_cases z : ∃ i, (A i).eval 0 ≠ 0
    · exact ⟨A,e,z⟩
    push Not at z
    have f (i) : X ∣ A i := X_dvd_iff.mpr (by rw [coeff_zero_eq_eval_zero,z])
    choose B g using f
    have nj : B j ≠ 0 := fun q => l (by rw [g,q,mul_zero])
    rw [g,natDegree_X_mul nj] at b
    refine ih (B j).natDegree b B le_rfl ?_ nj
    intro t nt a w
    have eq := e t nt a w
    simp only [g,eval_mul,eval_X,mul_assoc,← Finset.mul_sum] at eq
    exact (mul_eq_zero.mp eq).resolve_left nt

theorem sliced_equation {U : ℂ → ComplexMat m}
    (path : PolyMat U) (free : AlgebraicIndependent ℚ (flat (U 1))) (r : ℕ) :
    ∃ A : CurveEquation (centreCount m r), obeys U r A ∧ ∃ i, (A i).eval 0 ≠ 0 := by
  classical
  obtain ⟨p,⟨np,hp⟩,deg⟩ := (central_minimum m r).1
  let d := centreCount m r
  have parts (i : Fin (d+1)) :
      ∃ a b : Polynomial ℂ, ∀ t (φ : DataField m →+* ℂ),
        (∀ j, φ (dataVar m j) = flat (U t) j) →
        b.eval t ≠ 0 ∧ φ (p.coeff i.val) * b.eval t = a.eval t := by
    obtain ⟨a,b,⟨A,e⟩,⟨B,f⟩,l⟩ :=
      RationalOn.coeff (u:=fun t => flat (U t)) (fun j => path j.1 j.2) (p.coeff i.val)
    exact ⟨A,B,fun t φ g => by rw [e,f]; exact l t φ g⟩
  choose a b t using parts
  let D := ∏ i, b i
  let A (i : Fin (d+1)) := a i * ∏ j ∈ Finset.univ.erase i, b j
  have clear (s : ℂ) (φ : DataField m →+* ℂ)
      (g : ∀ j, φ (dataVar m j) = flat (U s) j) (i) :
      (A i).eval s = φ (p.coeff i.val) * D.eval s := by
    simp only [A, D, eval_mul, eval_prod]
    rw [← (t i s φ g).2, mul_assoc, Finset.mul_prod_erase _ (fun l => (b l).eval s) (Finset.mem_univ i)]
  let j : Fin (d+1) := Fin.last d
  apply remove_power (U:=U) (A:=A) _ j
  · obtain ⟨φ,g⟩ := embed_data free
    have v : D.eval 1 ≠ 0 := by
      unfold D
      rw [eval_prod]
      exact Finset.prod_ne_zero_iff.mpr fun i _ => (t i 1 φ g).1
    have w : φ (p.coeff j.val) ≠ 0 := by
      have e : j.val = p.natDegree := deg.symm
      rw [e]
      exact (map_ne_zero_iff φ φ.injective).mpr (leadingCoeff_ne_zero.mpr np)
    intro z
    exact mul_ne_zero w v ((clear 1 φ g j).symm.trans (by rw [z,eval_zero]))
  · intro s _ l z
    obtain ⟨φ,g⟩ := embed_data l
    let := φ.toAlgebra
    have B := (relation_iff _ _ _).mp hp
    have G : (algebraMap (DataField m) ℂ).mapMatrix (genericMatrix m) = U s :=
      Matrix.ext fun x y => g (x,y)
    rw [G] at B
    have r0 : (p.map φ).eval (value (U s) z.val)=0 := B z
    rw [eval_map, eval₂_eq_sum_range, deg, Finset.sum_range] at r0
    calc
      _ = (∑ i : Fin (d+1), φ (p.coeff i.val) * value (U s) z.val ^ i.val) * D.eval s := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by rw [clear s φ g]; ring
      _ = 0 := by rw [r0,zero_mul]

def initialEquation (A : CurveEquation d) : Polynomial ℂ :=
  ∑ i, C ((A i).eval 0) * X^i.val

theorem initial_nonzero {A : CurveEquation d} (h : ∃ i, (A i).eval 0 ≠ 0) :
    initialEquation A ≠ 0 := by
  obtain ⟨i,hi⟩ := h
  intro e
  apply hi
  have s := congrArg (fun p : Polynomial ℂ => p.coeff i.val) e
  simp only [initialEquation,finsetSum_coeff,coeff_C_mul_X_pow,coeff_zero,Fin.val_inj] at s
  simpa using s

theorem initial_bound (A : CurveEquation d) : (initialEquation A).natDegree ≤ d := by
  refine natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
  exact natDegree_C_mul_X_pow_le _ _ |>.trans (Nat.le_of_lt_succ i.isLt)

end SP03.Series
end
