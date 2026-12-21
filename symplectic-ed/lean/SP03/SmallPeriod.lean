module
public import SP03.SmallTurn

/-! Local multiplicity bounds ramification in the squared parameter. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Small
open Ray Matrix Function Polynomial
open scoped Polynomial.Bivariate
variable {m : ℕ} {U Z : ComplexMat m} {P : ℂ[X][Y]} {w : ℂ}

abbrev Fiber (U : ComplexMat m) (w : ℂ) := {x : Entire U // price x=w}

theorem fiber_size (a : AlgebraicIndependent ℚ (flat U)) (b : Realizes U P) (w : ℂ) :
    Nat.card (Fiber U w) = rootMultiplicity w (P.map (evalRingHom 0)) := by
  obtain ⟨v,h⟩ := at_zero a b
  rw [h,mult_product]
  exact Nat.card_congr (v.subtypeEquiv (p:=fun i => price (v i)=w)
    (q:=fun x => price x=w) (fun _ => Iff.rfl)).symm

def next (x : Fiber U w) : Fiber U w :=
  ⟨move x.val,(move_price x.val).trans x.property⟩

theorem next_injective : Injective (next (U:=U) (w:=w)) :=
  fun _ _ h => Subtype.ext (move_inj (congrArg Subtype.val h))

theorem next_coeff (x : Fiber U w) (n : ℕ) (i j : Idx m) (q : ℚ) :
    (((next^[n] x).val.val) i j).coeff q =
    phase ((n:ℚ)*((q+1)/2)) * (x.val.val i j).coeff q := by
  induction n with
  | zero => simp [phase]
  | succ n ih =>
    rw [iterate_succ_apply']
    change ((move (next^[n] x).val).val i j).coeff q=_
    rw [move_coeff,ih,Nat.cast_succ,add_mul,one_mul,phase_add,mul_assoc,mul_left_comm]

def Support (n : ℕ) (X : Mat m F) :=
  ∀ i j q, (X i j).coeff q≠0 → ∃ k : ℤ, (n:ℚ)*((q+1)/2)=(k:ℚ)

theorem period_iff (x : Fiber U w) (n : ℕ) :
    IsPeriodicPt next n x ↔ Support n x.val.val := by
  constructor
  · intro h i j q ne
    have r := next_coeff x n i j q
    rw [show next^[n] x=x from h] at r
    exact (phase_one_iff _).mp (mul_right_cancel₀ ne (r.symm.trans (one_mul _).symm))
  intro h
  apply Subtype.ext
  apply Subtype.ext
  ext i j q
  rw [next_coeff]
  by_cases z : (x.val.val i j).coeff q=0
  · rw [z,mul_zero]
  rw [(phase_one_iff _).mpr (h i j q z),one_mul]

theorem price_period (a : AlgebraicIndependent ℚ (flat U)) (b : Realizes U P)
    (x : Entire U) :
    ∃ e : ℕ, 0<e ∧ e ≤ rootMultiplicity (price x) (P.map (evalRingHom 0)) ∧
      ∀ n : ℕ, Support n x.val ↔ e ∣ n := by
  obtain ⟨v⟩ := size a
  let := Fintype.ofEquiv _ v.symm
  let := Fintype.ofFinite (Fiber U (price x))
  let y : Fiber U (price x) := ⟨x,rfl⟩
  refine ⟨minimalPeriod next y,
    minimalPeriod_pos_of_mem_periodicPts (next_injective.mem_periodicPts y),
    by rw [← fiber_size a b,Nat.card_eq_fintype_card]; exact minimalPeriod_le_card,?_⟩
  intro n
  change Support n y.val.val ↔ _
  rw [← period_iff]
  exact ⟨IsPeriodicPt.minimalPeriod_dvd,fun d =>
    (isPeriodicPt_minimalPeriod _ _).trans_dvd d⟩

theorem odd_exponents (a : AlgebraicIndependent ℚ (flat U)) (x : Escaping U)
    {i j : Idx m} {c : ℂ} (r : Rigid U Z i j) (z : Z i j=1)
    (h : headPole x=c • Z) (n : c≠0) :
    ∀ u v q, (x.val.val u v).coeff q ≠ 0 → ∃ k : ℤ, q = 2*(k:ℚ)-1 := by
  have g := equal_price a x r z h n (move x.val) (move_price x.val)
  intro u v q t
  have d := move_coeff x.val u v q
  rw [g] at d
  obtain ⟨k,b⟩ := (phase_one_iff _).mp (mul_right_cancel₀ t (d.symm.trans (one_mul _).symm))
  exact ⟨k,by linarith⟩

theorem finite_level_support (a : AlgebraicIndependent ℚ (flat U)) (x : Bounded U) :
    lattice 1 x.val.val := by
  have h : low 0 (move (move x.val)).val := by
    intro i j q l
    rw [move_coeff,move_coeff,x.property i j q l,mul_zero,mul_zero]
  let y : Bounded U := ⟨move (move x.val),h⟩
  have t : part 0 y.val.val=part 0 x.val.val := by
    ext i j
    change ((move (move x.val)).val i j).coeff 0=_
    rw [move_coeff,move_coeff,zero_add,phase_half,neg_one_mul,neg_one_mul,neg_neg]
    rfl
  have e := (exactly a).1 (show specializeMatrix U y=specializeMatrix U x from
    Subtype.ext (congrArg flipJ t))
  intro i j q n
  have v : (y.val.val i j).coeff q=phase (q+1)*(x.val.val i j).coeff q := by
    change ((move (move x.val)).val i j).coeff q=_
    rw [move_coeff,move_coeff,← mul_assoc,← phase_add,add_halves]
  rw [e] at v
  obtain ⟨k,b⟩ := (phase_one_iff _).mp (mul_right_cancel₀ n (v.symm.trans (one_mul _).symm))
  exact ⟨k-1,by push_cast; linarith⟩

end SP03.Series.Small
end
