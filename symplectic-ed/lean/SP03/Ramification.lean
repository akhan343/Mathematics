module
public import SP03.Strata
public import TauCeti.RingTheory.HahnSeries.Twist
public import Mathlib.Dynamics.PeriodicPts.Lemmas

/-! Formal monodromy at a specified central matrix. -/
@[expose] public section
noncomputable section
namespace SP03.Series
open HahnSeries Matrix Function
variable {m : ℕ} {U Z : ComplexMat m} {X : Mat m F}

def phase (q : ℚ) : ℂ := Complex.exp ((q:ℂ) * (2 * Real.pi * Complex.I))

theorem phase_one_iff (q : ℚ) : phase q = 1 ↔ ∃ k : ℤ, q = (k:ℚ) := by
  have t : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  rw [phase,Complex.exp_eq_one_iff]
  apply exists_congr
  intro k
  rw [mul_left_inj' t]
  exact_mod_cast Iff.rfl

def character : Multiplicative ℚ →* ℂˣ where
  toFun q := Units.mk0 (phase q.toAdd) (Complex.exp_ne_zero _)
  map_one' := Units.ext (by change phase 0 = 1; simp [phase])
  map_mul' a b := Units.ext (by
    change phase (a.toAdd + b.toAdd) = phase a.toAdd * phase b.toAdd
    simp [phase,add_mul,Complex.exp_add])

attribute [-instance] HahnSeries.powerSeriesAlgebra in
def turn : F ≃+* F := (twistEquiv character).toRingEquiv

theorem turn_coeff (x : F) (q : ℚ) : (turn x).coeff q = phase q * x.coeff q :=
  coeff_twistEquiv character x q

theorem turn_s : turn parameter = parameter := by
  ext q
  rw [turn_coeff]
  by_cases h : q = 1
  · subst q
    rw [(phase_one_iff 1).mpr ⟨1,by simp⟩,one_mul]
  · simp [parameter,h]

theorem turn_input (U : ComplexMat m) :
    turn.mapMatrix (rescaled U) = rescaled U := by
  ext i j : 1
  change turn (parameter⁻¹ * C (U i j)) = parameter⁻¹ * C (U i j)
  rw [map_mul,map_inv₀,turn_s]
  congr 1
  ext q
  rw [turn_coeff]
  by_cases h : q = 0
  · subst q
    rw [(phase_one_iff 0).mpr ⟨0,by simp⟩,one_mul]
  · simp [HahnSeries.C,h]

theorem turn_part (X : Mat m F) : part 0 (turn.mapMatrix X) = part 0 X := by
  ext i j
  change (turn (X i j)).coeff 0 = _
  rw [turn_coeff,(phase_one_iff 0).mpr ⟨0,by simp⟩,one_mul]
  rfl

theorem turn_limit (X : Mat m F) : limit (turn.mapMatrix X) = limit X := by
  ext i j
  change (parameter * turn (X i j)).coeff 0 = (parameter * X i j).coeff 0
  rw [← turn_s,← map_mul,turn_s,turn_coeff,(phase_one_iff 0).mpr ⟨0,by simp⟩,one_mul]

def Above (U Z : ComplexMat m) := {X // critical (rescaled U) X ∧ limit X = Z}

def toRank (x : Above U Z) : Stratum U Z.rank :=
  ⟨x.val,x.property.1,congrArg Matrix.rank x.property.2⟩

theorem toRank_injective : Injective (toRank (U:=U) (Z:=Z)) :=
  fun _ _ e => Subtype.ext (congrArg (fun x : Stratum U Z.rank => x.val) e)

theorem finite_above (a : AlgebraicIndependent ℚ (flat U)) (Z : ComplexMat m) :
    Finite (Above U Z) := by
  let := finite_stratum a Z.rank
  exact Finite.of_injective _ toRank_injective

def monodromy (U Z : ComplexMat m) : Equiv.Perm (Above U Z) :=
  Equiv.subtypeEquiv turn.mapMatrix.toEquiv fun X => by
    change (_ ∧ _) ↔ (critical (rescaled U) (turn.mapMatrix X) ∧ limit (turn.mapMatrix X) = Z)
    rw [transport turn,turn_input,turn_limit]

def lattice (n : ℕ) (X : Mat m F) :=
  ∀ i j q, (X i j).coeff q ≠ 0 → ∃ k : ℤ, (n:ℚ)*q = (k:ℚ)

theorem iterate_coeff (x : Above U Z) (n : ℕ) (i j : Idx m) (q : ℚ) :
    (((monodromy U Z)^[n] x).val i j).coeff q =
      phase ((n:ℚ) * q) * (x.val i j).coeff q := by
  induction n with
  | zero => simp [phase]
  | succ n ih =>
    rw [iterate_succ_apply']
    change (turn _).coeff q = _
    rw [turn_coeff,ih]
    simp only [phase,Nat.cast_succ,add_mul,one_mul,Rat.cast_add,Complex.exp_add]
    ring

theorem periodic_iff (x : Above U Z) (n : ℕ) :
    IsPeriodicPt (monodromy U Z) n x ↔ lattice n x.val := by
  constructor
  · intro h i j q ne
    apply (phase_one_iff _).mp
    have d := iterate_coeff x n i j q
    rw [show (monodromy U Z)^[n] x = _ from h] at d
    exact mul_right_cancel₀ ne (d.symm.trans (one_mul _).symm)
  · intro h
    apply Subtype.ext
    ext i j q
    rw [iterate_coeff]
    by_cases ne : (x.val i j).coeff q = 0
    · rw [ne,mul_zero]
    · rw [(phase_one_iff _).mpr (h i j q ne),one_mul]

open scoped Nat
theorem ramification (a : AlgebraicIndependent ℚ (flat U)) (x : Above U Z) :
    ∃ e : ℕ, 0 < e ∧ e ≤ Nat.card (Above U Z) ∧
      Nat.card (Above U Z) ≤ weight m Z.rank ∧
      (∀ n : ℕ, lattice n x.val ↔ e ∣ n) := by
  let := finite_above a Z
  let := Fintype.ofFinite (Above U Z)
  let := finite_stratum a Z.rank
  refine ⟨minimalPeriod (monodromy U Z) x,
    minimalPeriod_pos_of_mem_periodicPts ((monodromy U Z).injective.mem_periodicPts x),
    by rw [Nat.card_eq_fintype_card]; exact minimalPeriod_le_card,
    by rw [weight_eq a]; exact Nat.card_le_card_of_injective _ toRank_injective,?_⟩
  intro n
  rw [← periodic_iff]
  exact ⟨IsPeriodicPt.minimalPeriod_dvd,fun d =>
    (isPeriodicPt_minimalPeriod _ _).trans_dvd d⟩

theorem common_denominator (a : AlgebraicIndependent ℚ (flat U))
    (c : critical (rescaled U) X) : lattice (edDegree m)! X := by
  let x : Above U (limit X) := ⟨X,c,rfl⟩
  obtain ⟨e,p,h,_,d⟩ := ramification a x
  obtain ⟨b⟩ := count a
  have le : Nat.card (Above U (limit X)) ≤ Nat.card (Fin (edDegree m)) := by
    let f : Above U (limit X) → Fin (edDegree m) := fun y => b ⟨y.val,y.property.1⟩
    exact Nat.card_le_card_of_injective f fun _ _ k =>
      Subtype.ext (congrArg (fun y : Branches U => y.val) (b.injective k))
  rw [Nat.card_fin] at le
  exact (d _).mpr (Nat.dvd_factorial p (h.trans le))

theorem unramified_split (a : AlgebraicIndependent ℚ (flat U))
    (s : Pencil.Split U) (c : critical (rescaled U) X) (z : limit X = 0) : lattice 1 X := by
  let x : Above U 0 := ⟨X,c,z⟩
  let y := monodromy U 0 x
  obtain ⟨b,w⟩ := reduce_zero a s c z
  have h := (reduce_zero a s y.property.1 y.property.2).1
  refine (periodic_iff x 1).mp (Subtype.ext ?_)
  change y.val = X
  exact (unique_lift a w).unique ⟨⟨h,turn_part X⟩,y.property.1⟩ ⟨⟨b,rfl⟩,c⟩

theorem vertex_unramified (a : AlgebraicIndependent ℚ (flat U))
    (c : critical (rescaled U) X) (z : limit X = 0) :
    ∀ i j q, (X i j).coeff q ≠ 0 → ∃ k : ℕ, q = (k:ℚ) := by
  obtain ⟨V,_,b,s,_⟩ := dense_degeneration (Pencil.generic_split m)
  obtain ⟨f,e⟩ := conjugate a b
  have h := (transport (extend_coeff f) _ _).mp c
  rw [preserves_input (U:=U) (V:=V) f (fun i j => e (i,j))] at h
  have w : limit ((extend_coeff f).mapMatrix X) = 0 := by
    rw [preserves_limit,z,map_zero]
  have g := (reduce_zero b s h w).1
  intro i j q ne
  have t : (((extend_coeff f).mapMatrix X) i j).coeff q ≠ 0 := by
    change (extend_coeff f _).coeff q ≠ 0
    rw [coeff_extend]
    exact (map_ne_zero_iff _ f.injective).mpr ne
  obtain ⟨k,hk⟩ := unramified_split b s h w i j q t
  rw [Nat.cast_one,one_mul] at hk
  have u : 0 ≤ q := le_of_not_gt fun l => t (g i j q l)
  rw [hk] at u ⊢
  have l : 0 ≤ k := by exact_mod_cast u
  exact ⟨k.toNat,by exact_mod_cast (Int.toNat_of_nonneg l).symm⟩

end SP03.Series
end
