module
public import SP03.SymmetricCutSpan
public import SP03.SymmetricCutComplete
public import SP03.ThinDegree

/-! A single filtered degree suffices after removing the infinitesimal orbit variables. -/
@[expose] public section
noncomputable section
namespace SP03.SymmetricCut
open Matrix Series Series.Gauge.Plane Series.Gauge.Plane.Pole
open Series.Gauge.Plane.Pole.Cut.Verify.SymmetricMarks
open PrimeFiber PrimeLift
set_option maxHeartbeats 2000000

open Compress Window MvPolynomial Module
variable {x : Params}

theorem injective_move (a : AlgebraicIndependent ℚ x) : Function.Injective (move (data x)) := by
  let e := Fintype.equivFin I
  let d (i) : ℂ := ((e i).val : ℂ)
  have inj : Function.Injective fun i => (d i)^2 := by
    intro i j t
    have r : (e i).val^2 = (e j).val^2 := by
      change ((e i).val : ℂ)^2 = ((e j).val : ℂ)^2 at t
      exact_mod_cast t
    exact e.injective (Fin.ext (Nat.pow_left_injective (by decide : 2 ≠ 0) r))
  let w (t : ℂ) := x + t • base d
  have p : ∀ i, PolyFn fun t => w t i :=
    fun i => (PolyFn.const _).add (PolyFn.var.mul (.const _))
  have inf := independent_infinite (u:=w) p (by simpa [w] using a)
  have b := injective_pencil (orbitMap (data x)) _ (diagonal_orbit inj)
  obtain ⟨t,v,h⟩ := inf.exists_notMem_finite b
  obtain ⟨f,k⟩ := conjugate a v
  have eq : f.toRingHom.mapMatrix (data x) = data x + t • diagonal d := by
    rw [map_data,show f.toRingHom ∘ x=w t from funext k,← at_base]
    ext i j
    simp only [data,Matrix.add_apply,Matrix.smul_apply,of_apply]
    cases slot i j <;> simp [w]
  intro r l m
  have g := congrArg f.toRingHom.mapMatrix m
  rw [movement,movement,eq,orbit_linear] at g
  have z := not_not.mp h g
  exact Prod.ext (Matrix.map_injective f.injective (congrArg Prod.fst z))
    (Matrix.map_injective f.injective (congrArg Prod.snd z))

theorem preserve_expand {m : ℕ} {U : ComplexMat m} (c : Chart U)
    (d : ℕ) {p : Chart.Small m ℂ} (h : p ∈ words (Reduced m) ℂ d) :
    c.expand p ∈ words (Entry m) ℂ d := by
  induction d generalizing p with
  | zero =>
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp h
    rw [map_smul,map_one]
    exact Submodule.smul_mem _ _ (one_word 0)
  | succ d ih =>
    let L := (words (Entry m) ℂ (d+1)).comap c.expand.toLinearMap
    have l : words (Reduced m) ℂ d ≤ L :=
      fun _ k => increasing _ (Nat.le_succ _) (ih k)
    have b : words (Reduced m) ℂ (d+1) ≤ L := by
      apply grow_le l
      intro i u k
      change c.expand (X i*u) ∈ words (Entry m) ℂ (d+1)
      rw [map_mul,show c.expand (X i) = _ from aeval_X _ _]
      let Y := c.sectionMap (Pi.single i 1)
      change (∑ j, ∑ r, Y r j • (X (r,j) : PrimeFiber.Pol m ℂ)) * c.expand u ∈ _
      rw [Finset.sum_mul]
      refine Submodule.sum_mem _ (fun j _ => ?_)
      rw [Finset.sum_mul]
      exact Submodule.sum_mem _ fun r _ => by
        rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ (times (ih k) _)
    exact b h

theorem chart_span {m : ℕ} {U : ComplexMat m} [Module.Finite ℂ (AlgebraAt U)]
    (c : Chart U) : QuadSpan.V (Chart.q U) (2*m*m) = ⊤ := by
  let q := (Chart.q U).comp c.expand
  have sur : Function.Surjective q := by
    intro y
    obtain ⟨p,e⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨c.shrink p,(c.expand_shrink p).trans e⟩
  have k (i) : c.rows i ∈ words (Reduced m) ℂ 2 := c.preserve 2 (Thin.two_steps U 0 i)
  have e (p) : q p = 0 ↔ p ∈ Ideal.span (Set.range c.rows) := by
    constructor
    · intro h
      have t := c.ideal_shrink _ (Ideal.Quotient.eq_zero_iff_mem.mp
        (show Ideal.Quotient.mk (PrimeFiber.ideal U) (c.expand p)=0 from h))
      rwa [c.shrink_expand] at t
    exact c.ideal_expand p
  have s := QuadSpan.span q sur k e
  rw [show Fintype.card (Reduced m) = 2*m*m from Fintype.card_fin _] at s
  apply top_unique
  intro y _
  obtain ⟨p,t,h⟩ := (show y ∈ QuadSpan.V q (2*m*m) by rw [s]; exact Submodule.mem_top)
  exact ⟨c.expand p,preserve_expand c _ t,h⟩

theorem through_all (a : AlgebraicIndependent ℚ x) : through x 32 = ⊤ := by
  let := (length a).1
  obtain ⟨c⟩ := chart_exists _ (injective_move a)
  exact chart_span c

theorem cutoff (a : AlgebraicIndependent ℚ x) :
    GenericCount 4 31392 ↔ ∃ h, score x 32 h ≤ 3652 := by
  have eq : jointAt x 32 = joint x := by rw [jointAt,through_all a,top_inf_eq]
  rw [exact_iff_joint a,← eq]
  constructor
  · intro g
    obtain ⟨h,v⟩ := eventually_exact a 32
    exact ⟨h,(v _ le_rfl).le.trans g⟩
  rintro ⟨h,g⟩
  exact (score_bound a _ h).trans g

#print axioms chart_span
#print axioms through_all
#print axioms cutoff

end SP03.SymmetricCut
end
