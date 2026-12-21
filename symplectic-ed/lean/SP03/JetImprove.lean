module
public import SP03.JetDirection

/-! Successive improvements of a free data jet by field embeddings. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Jet
open Matrix DiagonalLoss BoundaryRoute Gauge.Plane.Pole
set_option maxHeartbeats 2000000
variable {m : ℕ} {d : Idx m → ℂ} {V : ComplexMat m} {p q a b : ℚ} {U W X Y : Mat m F}

/-- The map fixes all powers and diagonal entries, and increases the order
of each difference from the identity by a uniform amount. -/
structure Close (d : Idx m → ℂ) (a : ℚ) (f : F →+* F) : Prop where
  powers : ∀ t : ℚ, f (HahnSeries.single t (1:ℂ)) = HahnSeries.single t (1:ℂ)
  base : f.mapMatrix (datum (diagonal d)) = datum (diagonal d)
  shift : ∀ {q : ℚ} {x : F}, Lower q x → Lower (q+a) (f x-x)

variable {f g : F →+* F}

theorem Close.move (k : Close d a f) (hx : low q X) :
    low (q+a) (f.mapMatrix X-X) := fun i j => k.shift (x:=X i j) (hx i j)

theorem Close.bound (k : Close d a f) (ha : 0 < a) (hx : low q X) :
    low q (f.mapMatrix X) := by
  simpa only [sub_add_cancel] using ((k.move hx).mono (by linarith : q ≤ q+a)).add hx

theorem Close.id (d : Idx m → ℂ) (a : ℚ) : Close d a (RingHom.id F) := by
  refine ⟨fun _ => rfl,rfl,?_⟩
  intro q x t s _
  simp

theorem Close.comp (k : Close d a f) (l : Close d b g) (ha : 0 < a) (h : a ≤ b) :
    Close d a (g.comp f) := by
  refine ⟨fun t => by rw [RingHom.comp_apply,k.powers,l.powers],?_,?_⟩
  · change g.mapMatrix (f.mapMatrix _) = _
    rw [k.base,l.base]
  intro q x hx
  have e : Lower q (f x) := by
    intro r s
    have u := k.shift hx r (by linarith)
    rwa [HahnSeries.coeff_sub,hx r s,sub_zero] at u
  intro r s
  have u := l.shift e r (by linarith)
  have v := k.shift hx r s
  rw [RingHom.comp_apply,HahnSeries.coeff_sub]
  rw [HahnSeries.coeff_sub] at u v
  exact sub_eq_zero.mpr ((sub_eq_zero.mp u).trans (sub_eq_zero.mp v))

theorem improve (h : AlgebraicIndependent ℚ (Sum.elim d (flat V)))
    (ha : 0 < a) (hb : a ≤ b) (k : low (p+a) (U-mono p V))
    (j : low (p+b) (U-Y)) :
    ∃ g : F →+* F, Close d b g ∧ low (p+b+a) (g.mapMatrix U-Y) := by
  have hb' := ha.trans_le hb
  obtain ⟨D,hd,z,u,t⟩ := direction h (p:=p) (b:=b)
    (show low (p+b) (Y-U) by simpa using j.neg)
  let g := expHigh hb' D hd
  have n : Close d b g := by
    refine ⟨fun r => high_fixed hb' D hd (t r),?_,fun e => expHigh_lower hb' D hd e⟩
    exact Matrix.ext fun i l => high_fixed hb' D hd
      (congrArg (fun A : Mat m F => A i l) z)
  refine ⟨g,n,?_⟩
  have v : low p U := by
    simpa only [sub_add_cancel] using
      (k.mono (by linarith : p ≤ p+a)).add (mono_low p V)
  have y : low (p+a+b) (md D (U-mono p V)) :=
    fun i l => hd (x:=(U-mono p V) i l) (k i l)
  have w : md D (U-mono p V)=md D U-md D (mono p V) :=
    Matrix.ext fun i l => map_sub D (U i l) (mono p V i l)
  rw [w,u] at y
  have x : low (p+2*b) (g.mapMatrix U-U-md D U) :=
    fun i l => expHigh_second hb' D hd (x:=U i l) (v i l)
  convert (x.mono (by linarith : p+b+a ≤ p+2*b)).add (y.mono (by linarith)) using 1
  abel

#print axioms improve

end SP03.Series.Jet
end
