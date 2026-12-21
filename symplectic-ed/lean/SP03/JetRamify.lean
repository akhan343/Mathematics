module
public import SP03.JetLift
public import SP03.FlowRayTransfer
public import SP03.Ramification

/-! Positive rational reindexing and a unit twist take a ramified
quadratic or higher-order jet to a free ray of order one. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Jet
open HahnSeries Matrix DiagPhase DiagPhase.FlowPole
set_option maxHeartbeats 2200000

namespace Reindex
variable {m : ℕ} {a q : ℚ} {r : ℂ} {X : Mat m F}

def shrink (a : ℚ) : ℚ →+ ℚ where
  toFun x := x/a
  map_zero' := zero_div _
  map_add' _ _ := add_div _ _ _

theorem inj (ha : 0 < a) : Function.Injective (shrink a) :=
  fun _ _ h => (div_left_inj₀ ha.ne').mp h

theorem increasing (ha : 0 < a) (x y : ℚ) : shrink a x ≤ shrink a y ↔ x ≤ y :=
  div_le_div_iff_of_pos_right ha

def divide (ha : 0 < a) : F →+* F :=
  embDomainRingHom (shrink a) (inj ha) (increasing ha)

theorem divide_coeff (ha : 0 < a) (x : F) (q : ℚ) : (divide ha x).coeff (q/a) = x.coeff q :=
  embDomain_mk_coeff (inj ha) (increasing ha) (x:=x) (a:=q)

def weight (r : ℂ) (q : ℚ) : ℂ := Complex.exp ((q:ℂ) * Complex.log r⁻¹)

def unitChar (r : ℂ) : Multiplicative ℚ →* ℂˣ where
  toFun q := Units.mk0 (weight r q.toAdd) (Complex.exp_ne_zero _)
  map_one' := Units.ext (by change weight r 0 = 1; simp [weight])
  map_mul' x y := Units.ext (by
    change weight r (x.toAdd + y.toAdd) = weight r x.toAdd * weight r y.toAdd
    simp [weight, add_mul, Complex.exp_add])

attribute [-instance] HahnSeries.powerSeriesAlgebra in
def rescale (ha : 0 < a) (r : ℂ) : F →+* F :=
  (twistEquiv (unitChar r)).toRingEquiv.toRingHom.comp (divide ha)

theorem coeff (ha : 0 < a) (r : ℂ) (x : F) (q : ℚ) :
    (rescale ha r x).coeff (q/a) = weight r (q/a) * x.coeff q := by
  rw [← divide_coeff ha x q]
  exact coeff_twistEquiv (unitChar r) (divide ha x) _

theorem scaled_low (ha : 0 < a) (r : ℂ) (x : low q X) :
    low (q/a) ((rescale ha r).mapMatrix X) := by
  intro i j p l
  change (rescale ha r (X i j)).coeff p = 0
  rw [← mul_div_cancel_right₀ p ha.ne',coeff,x i j _ ((lt_div_iff₀ ha).mp l),mul_zero]

theorem scaled_part (ha : 0 < a) (r : ℂ) (X : Mat m F) (q : ℚ) :
    part (q/a) ((rescale ha r).mapMatrix X) = weight r (q/a) • part q X :=
  Matrix.ext fun i j => coeff ha r (X i j) q

theorem scaled_mono (ha : 0 < a) (r : ℂ) (L : ComplexMat m) (q : ℚ) :
    (rescale ha r).mapMatrix (mono q L) = mono (q/a) (weight r (q/a) • L) := by
  ext i j p
  change (rescale ha r (HahnSeries.single q (L i j))).coeff p =
    (HahnSeries.single (q/a) (weight r (q/a) * L i j)).coeff p
  rw [← mul_div_cancel_right₀ p ha.ne', coeff]
  by_cases l : p*a = q
  · rw [l, coeff_single_same, coeff_single_same]
  rw [coeff_single_of_ne l, mul_zero, coeff_single_of_ne (mt (div_left_inj₀ ha.ne').mp l)]

theorem scaled_data (ha : 0 < a) (r : ℂ) (D : ComplexMat m) :
    (rescale ha r).mapMatrix (datum D) = datum D := by
  change (rescale ha r).mapMatrix (mono 0 D) = mono 0 D
  rw [scaled_mono, zero_div, show weight r 0 = 1 by simp [weight], one_smul]

theorem scaled_ray (ha : 0 < a) (hr : r ≠ 0) (V : ComplexMat m) :
    (rescale ha r).mapMatrix (mono a (r • V)) = mono 1 V := by
  have j : weight r 1 = r⁻¹ := by simp [weight,Complex.exp_log (inv_ne_zero hr)]
  rw [scaled_mono, div_self ha.ne', j, inv_smul_smul₀ hr]

end Reindex
open Reindex

theorem ramified_hit {d : Idx 4 → ℂ} {V L : ComplexMat 4} {U X : Mat 4 F} {r : ℂ}
    {q a b : ℚ} (h : AlgebraicIndependent ℚ (Sum.elim d (flat V))) (hr : r ≠ 0)
    (ha : 0 < a) (hb : 0 < b) (k : critical U X) (l : low q X) (p : part q X = L)
    (v : low (a+b) (U-(datum (diagonal d)+mono a (r • V)))) :
    Hit (ray d V) (q/a) L := by
  have w : low (1+b/a) ((Reindex.rescale ha r).mapMatrix U - target d V 1) := by
    have y := scaled_low ha r v
    rw [map_sub, map_add, scaled_data, scaled_ray ha hr, add_div, div_self ha.ne'] at y
    exact y
  have t := (critical_embedding (Reindex.rescale ha r) U X).mp k
  obtain ⟨Z,z,u,g⟩ := exact_lead h (div_pos hb ha) w (scaled_low ha r l) t
  refine ⟨Z,Reindex.weight r (q/a),z,u,Complex.exp_ne_zero _,?_⟩
  rw [g,scaled_part,p]

#print axioms ramified_hit
end SP03.Series.Jet
end
