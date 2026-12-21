module
public import SP03.JetConverge

/-! Straightening a free leading coefficient by an isometric field automorphism. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Jet
open Matrix DiagonalLoss BoundaryRoute Gauge.Plane.Pole
set_option maxHeartbeats 2000000
variable {m : ℕ} {d : Idx m → ℂ} {V : ComplexMat m} {p q a b : ℚ} {U W X Y : Mat m F}

variable {f : F →+* F}

theorem Close.keeps (c : Close d a f) (ha : 0 < a) {x : F} (h : Lower q x) :
    Lower q (f x) := by
  intro r e
  have l := c.shift h r (by linarith)
  rwa [HahnSeries.coeff_sub,h r e,sub_zero] at l

theorem Close.leading (c : Close d a f) (ha : 0 < a) (x : low q X) :
    part q (f.mapMatrix X) = part q X := by
  have l := low_iff.mp (c.move x) q (by linarith)
  rwa [part_sub,sub_eq_zero] at l

theorem Close.onto (c : Close d a f) (ha : 0 < a) : Function.Surjective f := by
  intro y
  obtain ⟨q,k⟩ := scalar_bound y
  let s : ℕ → F := Nat.rec 0 fun _ z => z+(y-f z)
  have step (n) : s (n+1) = s n + (y-f (s n)) := rfl
  have e (n : ℕ) : Lower (q+n*a) (y-f (s n)) := by
    induction n with
    | zero => simpa [show s 0=0 from rfl] using k
    | succ n ih =>
      have l := c.shift ih
      rw [step,map_add,Nat.cast_succ,add_mul,one_mul,← add_assoc,
        show y-(f (s n)+f (y-f (s n))) = -(f (y-f (s n))-(y-f (s n))) by abel]
      intro r w
      rw [HahnSeries.coeff_neg,l r w,neg_zero]
  have u (n : ℕ) : Lower (q-a+a+n*a) (s (n+1)-s n) := by
    rw [step,add_sub_cancel_left,sub_add_cancel]
    exact e n
  obtain ⟨x,v⟩ := complete ha u
  have w : Converges (fun n => f (s n)) (f x) := by
    apply conv_iff.mpr
    intro r
    filter_upwards [conv_iff.mp v r] with n j
    rw [← map_sub]
    exact c.keeps ha j
  have z : Converges (fun n => f (s n)) y := by
    apply conv_iff.mpr
    intro r
    obtain ⟨i,l⟩ := (affine q ha).reaches r
    filter_upwards [Filter.eventually_ge_atTop i] with n j
    have g : r < q+n*a := l.trans_le ((affine q ha).inc j)
    intro t h
    rw [← neg_sub y,HahnSeries.coeff_neg,e n t (h.trans g),neg_zero]
  exact ⟨x,w.eq z fun _ => rfl⟩

/-- No discreteness, simplicity, or finiteness assumption on any critical
fiber. The automorphism can act nontrivially on the coefficient field. -/
theorem straighten (h : AlgebraicIndependent ℚ (Sum.elim d (flat V)))
    (ha : 0 < a) (u : low (p+a) (U-mono p V)) (y : low (p+a) (Y-mono p V)) :
    ∃ g : F ≃+* F, Close d a g.toRingHom ∧ g.toRingHom.mapMatrix U=Y := by
  obtain ⟨f,_,k,e,t⟩ := walk h ha u y
  obtain ⟨g,c⟩ := assemble_hom ha e
  have near : Close d a g := by
    refine ⟨fun r => (c _).eq (.const _) fun n => (k n).powers r,
      (on_matrix c _).equal (.const _) fun n => (k n).base,?_⟩
    intro q x hx
    exact (c x).stable fun n => (k n).shift hx
  exact ⟨RingEquiv.ofBijective g ⟨g.injective,near.onto ha⟩,near,
    (on_matrix c _).equal t fun _ => rfl⟩

theorem transport (h : AlgebraicIndependent ℚ (Sum.elim d (flat V)))
    (ha : 0 < a) (u : low (p+a) (U-mono p V)) (y : low (p+a) (Y-mono p V)) :
    ∃ g : F ≃+* F, Close d a g.toRingHom ∧
     ∀ X, critical (BoundaryRoute.input d U) X ↔
       critical (BoundaryRoute.input d Y) (g.toRingHom.mapMatrix X) := by
  obtain ⟨g,k,t⟩ := straighten h ha u y
  refine ⟨g,k,fun X => ?_⟩
  have e : g.toRingHom.mapMatrix (BoundaryRoute.input d U)=BoundaryRoute.input d Y := by
    rw [BoundaryRoute.input,BoundaryRoute.input,map_add,k.base,t]
  exact (critical_embedding g.toRingHom _ _).trans (by rw [e])

#print axioms straighten
#print axioms transport

end SP03.Series.Jet
end
