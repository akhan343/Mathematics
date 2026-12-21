module
public import SP03.JetImprove

/-! A cofinal sequence of embeddings transporting a free jet. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Jet
open Matrix DiagonalLoss BoundaryRoute Gauge.Plane.Pole
set_option maxHeartbeats 2000000
variable {m : ℕ} {d : Idx m → ℂ} {V : ComplexMat m} {p q a b : ℚ} {U W X Y : Mat m F}

/-- Consecutive embeddings differ by more and more orders uniformly in
the input valuation. -/
def Steps (a : ℚ) (f : ℕ → F →+* F) :=
    ∀ {q : ℚ} {x : F}, Lower q x → ∀ n : ℕ, Lower (q+a+n*a) (f (n+1) x - f n x)

theorem walk (h : AlgebraicIndependent ℚ (Sum.elim d (flat V)))
    (ha : 0 < a) (u : low (p+a) (U-mono p V)) (y : low (p+a) (Y-mono p V)) :
    ∃ f : ℕ → F →+* F, f 0 = RingHom.id F ∧ (∀ n, Close d a (f n)) ∧ Steps a f ∧
      Tends (fun n => (f n).mapMatrix U) Y := by
  classical
  let B := fun n : ℕ => { f : F →+* F // Close d a f ∧
    low (p+a+n*a) (f.mapMatrix U-Y) }
  have advance (n : ℕ) (f : B n) :
      ∃ g : B (n+1), ∀ (q : ℚ) (x : F), Lower q x →
        Lower (q+a+n*a) (g.val x - f.val x) := by
    have t : 0 ≤ (n:ℚ)*a := by positivity
    have e : low (p+a) (f.val.mapMatrix U - mono p V) := by
      simpa only [sub_add_sub_cancel] using
        (f.property.2.mono (by linarith : p+a ≤ p+a+n*a)).add y
    have j := f.property.2.mono (by linarith : p+(a+n*a) ≤ p+a+n*a)
    obtain ⟨g,l,k⟩ := improve h ha (by linarith) e j
    refine ⟨⟨g.comp f.val,f.property.1.comp l ha (by linarith),?_⟩,?_⟩
    · exact k.mono (by push_cast; linarith)
    intro q x v
    have w : Lower q (f.val x) := by
      intro r s
      have i := f.property.1.shift v r (by linarith)
      rwa [HahnSeries.coeff_sub,v r s,sub_zero] at i
    rw [add_assoc]
    exact l.shift w
  choose next' t using advance
  let first : B 0 := by
    refine ⟨RingHom.id F,Close.id d a,?_⟩
    change low (p+a+(0:ℕ)*a) (U-Y)
    simpa only [Nat.cast_zero,zero_mul,add_zero,sub_sub_sub_cancel_right] using u.sub y
  let f : (n : ℕ) → B n := Nat.rec first next'
  refine ⟨fun n => (f n).val,?_,fun n => (f n).property.1,?_,
    (affine (p+a) ha).tends fun n => (f n).property.2⟩
  · rfl
  intro q x v n
  exact t n (f n) q x v

#print axioms walk

end SP03.Series.Jet
end
