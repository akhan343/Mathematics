module
public import SP03.JetStationary

/-! All perturbations with jointly independent linear coefficients have the same escape cardinality. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Jet
open Matrix
set_option maxHeartbeats 3500000

open DiagPhase DiagPhase.FlowPole DiagonalLoss Gauge.Plane.Pole HahnSeries
variable {m : ℕ} {p a : ℚ} {d : Idx m → ℂ} {U Y : Mat m F}

theorem Close.reflect {f : F →+* F} (c : Close d a f) (ha : 0 < a) {x : F}
    (h : Lower p (f x)) : Lower p x := by
  intro r b
  by_contra ne
  have l : Lower x.order x := fun _ w => coeff_eq_zero_of_lt_order w
  have e := (order_le_of_coeff_ne_zero ne).trans_lt b
  have k := c.shift l x.order (by linarith)
  rw [coeff_sub,h _ e,zero_sub,neg_eq_zero] at k
  exact ne (by rw [coeff_order_eq_zero.mp k]; rfl)

theorem esc_equiv (g : F ≃+* F) (e : g.mapMatrix U=Y)
    (l : ∀ X : Mat m F, low 0 X ↔ low 0 (g.mapMatrix X)) :
    Nonempty (Esc U ≃ Esc Y) := by
  subst Y
  let b : DiagonalLoss.Solutions U ≃ DiagonalLoss.Solutions (g.mapMatrix U) :=
    Equiv.subtypeEquiv g.mapMatrix.toEquiv (Series.transport g U)
  exact ⟨Equiv.subtypeEquiv b (fun Z => not_congr (l Z.val))⟩

theorem equal_escape {V : ComplexMat m}
    (h : AlgebraicIndependent ℚ (Sum.elim d (flat V)))
    (ha : 0 < a) (u : low (p+a) (U-mono p V)) (y : low (p+a) (Y-mono p V)) :
    Nat.card (Esc (BoundaryRoute.input d U)) = Nat.card (Esc (BoundaryRoute.input d Y)) := by
  obtain ⟨g,k,t⟩ := straighten h ha u y
  have e : g.mapMatrix (BoundaryRoute.input d U)=BoundaryRoute.input d Y := by
    change g.toRingHom.mapMatrix _=_
    rw [BoundaryRoute.input,BoundaryRoute.input,map_add,k.base,t]
  obtain ⟨v⟩ := esc_equiv g e (fun _ => ⟨fun b i j => k.keeps ha (b i j),
    fun b i j => k.reflect ha (b i j)⟩)
  exact Nat.card_congr v

variable {d₀ : Idx 4 → ℂ} {V W : ComplexMat 4}

theorem ray_escape (h : AlgebraicIndependent ℚ (Sum.elim d₀ (flat V)))
    (k : AlgebraicIndependent ℚ (Sum.elim d₀ (flat W))) :
    Nat.card (Esc (ray d₀ V)) = Nat.card (Esc (ray d₀ W)) := by
  obtain ⟨f,r⟩ := Series.conjugate h k
  have t := FlowPole.map_ray (d:=d₀) f (fun i => r (.inl i)) V
  have m : f.mapMatrix V=W := Matrix.ext fun i j => r (.inr (i,j))
  rw [m] at t
  suffices l : ∀ X : Mat 4 F, low 0 X ↔ low 0 ((extend_coeff f).mapMatrix X) by
    obtain ⟨b⟩ := esc_equiv _ t l
    exact Nat.card_congr b
  intro X
  constructor
  · intro x i j q b
    change (extend_coeff f (X i j)).coeff q=0
    rw [coeff_extend,x i j q b,map_zero]
  intro x i j q b
  have v := x i j q b
  change (extend_coeff f (X i j)).coeff q=0 at v
  rw [coeff_extend] at v
  exact f.injective (v.trans (map_zero f).symm)

#print axioms equal_escape
#print axioms ray_escape

end SP03.Series.Jet
end
