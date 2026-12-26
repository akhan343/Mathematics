module
public import SP03.EscapeCeilPeriod

/-! A universal finite bound on the possible pole depths along a ray,
using the orders of the coefficients of the distance eliminant. -/
@[expose] public section
noncomputable section
namespace SP03.Series.EscapeCeil.Grid
open Matrix Gauge.Plane.Pole DiagPhase DiagPhase.FlowPole DiagonalLoss HahnSeries
set_option maxHeartbeats 1100000
variable {d : I → ℂ} {V : M} {q : ℚ} {X : HF} {s k : ℕ}

def cost (P : Polynomial F) :=
  (Finset.range P.natDegree).sup fun i => ⌈-(P.coeff i).order⌉₊

theorem cost_leading (P : Polynomial F) {i : ℕ} (g : i<P.natDegree) :
    -(cost P:ℚ) ≤ (P.coeff i).order := by
  have v : ⌈-(P.coeff i).order⌉₊ ≤ cost P :=
    Finset.le_sup (f:=fun j => ⌈-(P.coeff j).order⌉₊) (Finset.mem_range.mpr g)
  exact neg_le.mp ((Nat.le_ceil _).trans (by exact_mod_cast v))

theorem order_lower {P : Polynomial F} {x : F} (h : P.Monic) (r : P.IsRoot x)
    (n : x ≠ 0) : -(cost P:ℚ) ≤ x.order := by
  by_contra! lt
  have v : x.order < 0 := lt.trans_le (neg_nonpos.mpr (Nat.cast_nonneg _))
  rw [Polynomial.IsRoot.def,Polynomial.eval_eq_sum_range' (Nat.lt_succ_self P.natDegree),
    Finset.sum_range_succ,h.coeff_natDegree,one_mul] at r
  have w := congrArg (fun z : F => z.coeff ((P.natDegree:ℚ)*x.order)) r
  rw [coeff_add,HahnSeries.coeff_sum,Finset.sum_eq_zero,zero_add,HahnSeries.coeff_zero] at w
  · rw [← nsmul_eq_mul,← order_pow,coeff_order_eq_zero] at w
    exact pow_ne_zero _ n w
  intro i j
  have t := Finset.mem_range.mp j
  by_cases a : P.coeff i = 0
  · rw [a,zero_mul,HahnSeries.coeff_zero]
  apply coeff_eq_zero_of_lt_order
  rw [order_mul a (pow_ne_zero _ n),order_pow,nsmul_eq_mul]
  have z : (i:ℚ)+1 ≤ P.natDegree := by exact_mod_cast t
  linarith [mul_le_mul_of_nonpos_right z v.le,cost_leading P t]

def OnRay (d : I → ℂ) (V : M) (φ : DataField 4 →+* F) :=
  ∀ i : Entry 4, φ (dataVar 4 i) = ray d V i.1 i.2

theorem on_ray_exists (a : AlgebraicIndependent ℚ d) (h : FreeRay d V) :
    ∃ φ, OnRay d V φ := by
  obtain ⟨f⟩ := complex_model
  obtain ⟨ψ,k⟩ := embed_data
    (independent_input f (mono_low 1 V) (by rw [part_mono]; exact h.joint a))
  exact ⟨f.symm.toRingHom.comp ψ,fun i => by
    rw [RingHom.comp_apply,k]; exact f.symm_apply_apply _⟩

variable {φ : DataField 4 →+* F}

def distance (φ : DataField 4 →+* F) := (distanceEliminant 4).map φ

theorem distance_root (b : OnRay d V φ) (c : critical (ray d V) X) :
    (distance φ).IsRoot (value (ray d V) X) := by
  obtain ⟨f⟩ := complex_model
  have k : ∀ i, (f.toRingHom.comp φ) (dataVar 4 i)=flat (f.mapMatrix (ray d V)) i :=
    fun i => congrArg f (b i)
  have z := value_root _ k ((transport f _ _).mp c) (eliminant_identity 4)
  have t : f.toRingHom (value (ray d V) X)=
      value (f.mapMatrix (ray d V)) (f.mapMatrix X) := value_change f.toRingHom _ _
  rw [Polynomial.IsRoot.def,← Polynomial.map_map,← t,Polynomial.eval_map_apply] at z
  exact (map_eq_zero_iff _ f.injective).mp z

theorem order_bound (a : AlgebraicIndependent ℚ (Sum.elim d (flat V)))
    (b : OnRay d V φ) (c : critical (ray d V) X)
    (t : q<0) (l : low q X) (n : part q X ≠ 0) :
    -(cost (distance φ):ℚ) ≤ q+1 := by
  have v := BoundaryRoute.value_nonzero c (mono_low 1 V) one_pos l t
    (by rw [part_mono]; exact a) n
  have m : (distance φ).Monic := by
    let := function_field_finite 4
    exact (minpoly.monic (IsIntegral.of_finite _ (valueClass 4))).map φ
  exact (order_lower m (distance_root b c) (ne_zero_of_coeff_ne_zero v)).trans
    (order_le_of_coeff_ne_zero v)

theorem depth_bound (a : AlgebraicIndependent ℚ (Sum.elim d (flat V)))
    (b : OnRay d V φ) (h : 0<s) (g : 0<k) (y : Good d V s k X) :
    k ≤ (1+cost (distance φ))*s := by
  have u := order_bound a b y.1 (pole_neg h g) y.2.1 y.2.2.1
  have r := mul_le_mul_of_nonneg_right u (by exact_mod_cast h.le : 0 ≤ (s:ℚ))
  rw [add_mul,pole,mul_assoc,mul_comm (step s),step_one h] at r
  exact_mod_cast (show (k:ℚ) ≤ (1+cost (distance φ))*s by linarith)

#print axioms order_lower
#print axioms on_ray_exists
#print axioms order_bound
#print axioms depth_bound

end SP03.Series.EscapeCeil.Grid
end
