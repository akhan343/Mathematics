module
public import SP03.JetStraighten
public import SP03.JetRightCorrect
public import SP03.JetRightFinite

/-! From approximate quadratic equations to exact critical matrices on the prescribed ray. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Jet
open Matrix DiagonalLoss BoundaryRoute Gauge.Plane.Pole
set_option maxHeartbeats 2000000
variable {m : ℕ} {d : Idx m → ℂ} {V : ComplexMat m} {p q a b : ℚ} {U W X Y : Mat m F}

def target (d : Idx m → ℂ) (V : ComplexMat m) (p : ℚ) :=
  BoundaryRoute.input d (mono p V)

/-- Straighten free data, preserving the solution up to a controlled order. -/
theorem exact_ray (h : AlgebraicIndependent ℚ (Sum.elim d (flat V))) (ha : 0 < a)
    (w : low (p+a) (W-target d V p)) (x : low q X) (c : critical W X) :
    ∃ Z, critical (target d V p) Z ∧ low (q+a) (Z-X) := by
  let R := W - datum (diagonal d)
  have u : low (p+a) (R-mono p V) := by
    unfold R
    rw [sub_sub]
    exact w
  obtain ⟨g,k,e⟩ := transport h ha u (show low (p+a) (mono p V-mono p V) by
    rw [sub_self]; exact low_zero _)
  have z : BoundaryRoute.input d R = W := add_sub_cancel _ _
  exact ⟨_,(e X).mp (z.symm ▸ c),k.move x⟩

theorem lift_close (h : AlgebraicIndependent ℚ (Sum.elim d (flat V))) (ha : 0 < a)
    (x : low q X) (l : a ≤ b) (c : critical W Y)
    (v : low (q+b) (Y-X)) (w : low (p+a) (W-target d V p)) :
    ∃ Z, critical (target d V p) Z ∧ low (q+a) (Z-X) := by
  have y : low q Y := by
    simpa only [sub_add_cancel] using (v.mono (by linarith : q ≤ q+b)).add x
  obtain ⟨Z,k,t⟩ := exact_ray h ha w y c
  exact ⟨Z,k,by simpa only [sub_add_sub_cancel] using t.add (v.mono (by linarith))⟩

theorem target_low (d : Idx m → ℂ) (V : ComplexMat m) (hp : 0 ≤ p) :
    low 0 (target d V p) := (datum_low _).add ((mono_low p V).mono hp)

/-- Right symplectic and ordinary tangent equations, with the improved
order gain of the weighted retraction. -/
theorem lift_right (h : AlgebraicIndependent ℚ (Sum.elim d (flat V))) (ha : 0 < a)
    (hp : 0 ≤ p) (hq : q ≤ 0) (x : low q X) (e : low (p-q+a) (rightEqs (target d V p) X)) :
    ∃ Z, critical (target d V p) Z ∧ low (q+a) (Z-X) := by
  obtain ⟨Y,W,c,u,w⟩ := correct_right hq (by linarith) x (target_low d V hp) e
  exact lift_close h ha x (by linarith) c u (w.mono (by linarith))

theorem lift_original (h : AlgebraicIndependent ℚ (Sum.elim d (flat V))) (ha : 0 < a)
    (hp : 0 ≤ p) (hq : q ≤ 0) (x : low q X)
    (e : low (p-3*q+a) (PrimeLift.eqs (target d V p) X)) :
    ∃ Z, critical (target d V p) Z ∧ low (q+a) (Z-X) := by
  obtain ⟨Y,W,c,u,w⟩ := correct_critical hq (by linarith) x (target_low d V hp) e
  exact lift_close h ha x (by linarith) c u (w.mono (by linarith))

theorem agree (ha : 0 < a) (x : low q X) (j : low (q+a) (Y-X)) :
    low q Y ∧ part q Y=part q X := by
  have v := low_iff.mp j q (by linarith)
  rw [part_sub,sub_eq_zero] at v
  exact ⟨by simpa only [sub_add_cancel] using
    (j.mono (by linarith : q ≤ q+a)).add x,v⟩

theorem exact_lead (h : AlgebraicIndependent ℚ (Sum.elim d (flat V))) (ha : 0 < a)
    (w : low (p+a) (W-target d V p)) (x : low q X) (c : critical W X) :
    ∃ Z, critical (target d V p) Z ∧ low q Z ∧ part q Z=part q X := by
  obtain ⟨Z,k,l⟩ := exact_ray h ha w x c
  exact ⟨Z,k,agree ha x l⟩

theorem finite_lift {s k : ℕ} {A : RightFinite.Index s k → ComplexMat m}
    (h : AlgebraicIndependent ℚ (Sum.elim d (flat V))) (ha : 0 < a)
    (e : RightFinite.check s k (diagonal d) V A) :
    ∃ Z, critical (target d V (s*a)) Z ∧ low (-(k:ℚ)*a) Z ∧ part (-(k:ℚ)*a) Z=A 0 := by
  obtain ⟨x,y,u⟩ := RightFinite.verified ha e
  obtain ⟨Z,c,t⟩ := lift_right h ha (p:=s*a) (by positivity)
    (by exact mul_nonpos_of_nonpos_of_nonneg (by simp) ha.le) x (u.mono (by linarith))
  have j := agree ha x t
  exact ⟨Z,c,j.1,j.2.trans y⟩

#print axioms lift_right
#print axioms lift_original
#print axioms finite_lift

end SP03.Series.Jet
end
