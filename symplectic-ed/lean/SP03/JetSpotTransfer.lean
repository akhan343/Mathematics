module
public import SP03.JetSpotSample
public import SP03.JetFrameEquality

/-! A nonvanishing angular velocity on every independent moving cut. -/
@[expose] public section
noncomputable section
namespace SP03.Series.JetSpot
open Matrix JetFrame
set_option maxHeartbeats 3500000

variable {s : Place} {i : K} {u : ℂ} {d : Idx 4 → ℂ} {V : ComplexMat 4}

theorem At.div {x y : ℂ} {a b : K} (h : At s x a) (g : At s y b) (e : b≠0) :
    At s (x/y) (a/b) := by
  rw [div_eq_mul_inv,div_eq_mul_inv]
  exact h.mul (g.inv e)

theorem raw {x y z : ℂ} (j : At s x xp) (r : At s y (yp i)) (k : At s z zp) :
    Match s (normalN x y z) (n i) ∧ Match s (normalV x y z) (v i) := by
  have t := At.two s
  have a : xp≠0 := by decide +kernel
  have b : (2:K)*xp≠0 := by decide +kernel
  have c : (2:K)*xp*xp≠0 := by decide +kernel
  constructor
  · intro l m
    fin_cases l <;> fin_cases m
    · exact At.one s
    · exact At.zero s
    · exact At.zero s
    · exact j.neg
    · exact k.neg.div j a
    · exact r.neg
    · exact r.div j a
    exact k.neg
  intro l m
  fin_cases l <;> fin_cases m
  · exact (At.one s).half
  · exact At.zero s
  · exact At.zero s
  · exact (At.one s).neg.div (t.mul j) b
  · exact k.div (t.mul j) b
  · exact r.div ((t.mul j).mul j) c
  · exact r.neg.div (t.mul j) b
  exact k.div ((t.mul j).mul j) c

def nonflat (d : Idx 4 → ℂ) (u : ℂ) :=
  let X := normalN (1-u^2) (Complex.I*(1+u^2)) (2*u)
  let Y := normalV (1-u^2) (Complex.I*(1+u^2)) (2*u)
  let P := aD d*bD d
  let A := aD d*aD d+bD d*bD d
  let S := (Xᵀ*P*X)⁻¹
  axis (reduced Complex.I P A X Y S) ((-2:ℂ) • S) ≠ 0

theorem specialize (w : ∀ j, At s (d j) (sample j)) (t : At s u 2)
    (e : At s Complex.I i) (l : test i) : nonflat d u := by
  obtain ⟨h,r,hd,ht,eq⟩ := l
  have m : Match s (aD d*bD d) prod := by
    rw [product_eq]
    exact Match.diag fun j => (w (.inl j)).mul (w (.inr j))
  have y : Match s (aD d*aD d+bD d*bD d) squares := by
    rw [sum_eq]
    exact Match.diag fun j => ((w (.inl j)).pow 2).add ((w (.inr j)).pow 2)
  obtain ⟨a,b⟩ := raw ((At.one s).sub (t.pow 2))
    (e.mul ((At.one s).add (t.pow 2))) ((At.two s).mul t)
  have f : Match s _ (matF i) := (a.tr.mul m).mul a
  have g := f.inv h
  have z : (matF i)⁻¹ = invF i := by
    rw [← Matrix.one_mul (matF i)⁻¹,← r,Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h),Matrix.mul_one]
  rw [z] at g
  have j := (fit_reduced e m y a b g).axis_at (g.scale (At.two s).neg) hd ht
  exact j.ne (eq.trans_ne (by decide +kernel : (2:K)≠0))

theorem angular (a : AlgebraicIndependent ℚ d) (h : DiagPhase.FlowPole.FreeRay d V)
    (b : DiagPhase.FlowPole.SimpleCut d V u) : nonflat d u := by
  obtain ⟨s,j⟩ := choose_place (joint a h b) (Sum.elim sample (fun _ => 2))
  have r : ∀ i, At s (d i) (sample i) := fun i => j (.inl i)
  have y : At s u 2 := j (.inr ())
  rcases imaginary s with e|e
  · exact specialize r y e both.1
  exact specialize r y e both.2

#print axioms angular

end SP03.Series.JetSpot
end
