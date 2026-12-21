module
public import SP03.DiagLossFormula

/-! Polynomial paths can be followed to arbitrary Hahn precision while avoiding a countable set. -/
@[expose] public section
noncomputable section
namespace SP03.Series.DiagonalLoss
open Matrix Gauge.Plane.Pole PrimeLift PrimeFiber
variable {m n : ℕ} {D V : ComplexMat m} {U Z : Mat m F}

open HahnSeries
variable {r a b : ℚ} {x : F} {g : F ≃+* ℂ}

theorem Lower.weaken (h : Lower a x) (l : b ≤ a) : Lower b x :=
  fun q e => h q (lt_of_lt_of_le e l)

theorem Lower.positive_power (h : Lower a x) (l : 0 ≤ a) (k : ℕ) :
    Lower a (x ^ (k+1)) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [pow_succ]
    exact (ih.mul h).weaken (by linarith)

theorem approach (g : F ≃+* ℂ) (r : ℚ) {u : ℂ → ℂ} (h : PolyFn u) :
    ∃ a : ℚ, ∀ t : ℂ, Lower a (g.symm t) →
      Lower r (g.symm (u t)-g.symm (u 0)) := by
  obtain ⟨p,hp⟩ := h
  simp_rw [← hp]
  clear hp
  induction p using Polynomial.induction_on' with
  | add p q ih jh =>
    obtain ⟨a,u⟩ := ih
    obtain ⟨b,v⟩ := jh
    refine ⟨max a b,fun t l k w => ?_⟩
    rw [Polynomial.eval_add,Polynomial.eval_add,map_add,map_add,add_sub_add_comm,coeff_add,
      u t (l.weaken (le_max_left a b)) k w,v t (l.weaken (le_max_right a b)) k w,add_zero]
  | monomial n c =>
    cases n with
    | zero => exact ⟨0,fun t _ k _ => by simp⟩
    | succ n =>
      let a := max (r - (g.symm c).order) 0
      refine ⟨a,fun t l => ?_⟩
      have p : Lower (g.symm c).order (g.symm c) := fun _ e => coeff_eq_zero_of_lt_order e
      have w : r ≤ (g.symm c).order + a := by
        have v : r - (g.symm c).order ≤ a := le_max_left _ _
        linarith
      rw [Polynomial.eval_monomial,Polynomial.eval_monomial,zero_pow (Nat.succ_ne_zero _),
        mul_zero,map_zero,sub_zero,map_mul,map_pow]
      exact (p.mul (l.positive_power (le_max_right _ _) n)).weaken w

theorem approach_mat (g : F ≃+* ℂ) (r : ℚ) {W : ℂ → ComplexMat m} (h : PolyMat W) :
    ∃ a : ℚ, ∀ t : ℂ, Lower a (g.symm t) →
      low r (g.symm.mapMatrix (W t) - g.symm.mapMatrix (W 0)) := by
  choose a b using fun i : Entry m => approach g r (h i.1 i.2)
  obtain ⟨c,k⟩ := (Set.finite_range a).bddAbove
  refine ⟨c,fun t u i j => b (i,j) t (u.weaken (k (Set.mem_range_self _)))⟩

theorem small_parameter (g : F ≃+* ℂ) (a : ℚ) {s : Set ℂ} (h : s.Countable) :
    ∃ t : ℂ, Lower a (g.symm t) ∧ t ∉ s := by
  have : Uncountable ℂ := Complex.ofReal_injective.uncountable
  let u (z : ℂ) := g (single a z)
  have i : Function.Injective u := g.injective.comp (single_injective a)
  by_contra! w
  apply Set.not_countable_univ (α:=ℂ)
  apply (h.preimage i).mono
  intro z _
  apply w (u z)
  simp only [u,RingEquiv.symm_apply_apply]
  intro q l
  simp [l.ne]

end SP03.Series.DiagonalLoss
end
