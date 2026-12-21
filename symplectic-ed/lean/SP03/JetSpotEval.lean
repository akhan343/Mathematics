module
public import SP03.JetSpotTest
public import SP03.JetSpotTransfer

/-! Simultaneous evaluation of the angular equation and all its denominators. -/
@[expose] public section
noncomputable section
namespace SP03.Series.JetSpot
open Matrix JetFrame
set_option maxHeartbeats 3500000

def nx (z : ℂ) := normalN (1-z^2) (Complex.I*(1+z^2)) (2*z)
def vx (z : ℂ) := normalV (1-z^2) (Complex.I*(1+z^2)) (2*z)
def fx (d : Idx 4 → ℂ) (z : ℂ) := (nx z)ᵀ * (aD d*bD d) * nx z
def sx (d : Idx 4 → ℂ) (z : ℂ) := (fx d z)⁻¹
def px (d : Idx 4 → ℂ) (z : ℂ) := reduced Complex.I (aD d*bD d)
  (aD d*aD d+bD d*bD d) (nx z) (vx z) (sx d z)
def qx (d : Idx 4 → ℂ) (z : ℂ) := (-2:ℂ) • sx d z
def angle (d : Idx 4 → ℂ) (z : ℂ) := axis (px d z) (qx d z)

variable {s : Place} {i t : K} {u : ℂ} {d : Idx 4 → ℂ}
theorem on_columns {t : K} (l : 1-t^2≠0) {x y z : ℂ} (j : At s x (1-t^2)) (r : At s y (i*(1+t^2))) (k : At s z (2*t)) :
    Match s (normalN x y z) (nn i t) ∧ Match s (normalV x y z) (vv i t) := by
  have two := At.two s
  have a : (1-t^2)≠0 := l
  have b : (2:K)*(1-t^2)≠0 := mul_ne_zero (by decide +kernel) l
  have c : (2:K)*(1-t^2)*(1-t^2)≠0 := mul_ne_zero b l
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
  · exact (At.one s).neg.div (two.mul j) b
  · exact k.div (two.mul j) b
  · exact r.div ((two.mul j).mul j) c
  · exact r.neg.div (two.mul j) b
  exact k.div ((two.mul j).mul j) c


structure Evaluates (s : Place) (d : Idx 4 → ℂ) (i : K) : Prop where
  point : ∀ j, At s (d j) (sample j)
  imag : At s Complex.I i
  sign : i=4 ∨ i=13

theorem eval_grid (w : Evaluates s d i) (l : safe i t) (r : At s u t) :
    Match s (fx d u) (ff i t) ∧ Fits s (px d u) (grid i t) ∧
    Match s (qx d u) (qq i t) ∧ At s (angle d u) (axis (grid i t) (qq i t)) := by
  have m : Match s (aD d*bD d) prod := by
    rw [product_eq]
    exact Match.diag fun j => (w.point (.inl j)).mul (w.point (.inr j))
  have y : Match s (aD d*aD d+bD d*bD d) squares := by
    rw [sum_eq]
    exact Match.diag fun j => ((w.point (.inl j)).pow 2).add ((w.point (.inr j)).pow 2)
  obtain ⟨a,b⟩ := on_columns l.1 ((At.one s).sub (r.pow 2))
    (w.imag.mul ((At.one s).add (r.pow 2))) ((At.two s).mul r)
  have f : Match s (fx d u) (ff i t) := (a.tr.mul m).mul a
  have g := f.inv l.2.1
  have p : Fits s (px d u) (grid i t) := fit_reduced w.imag m y a b g
  have q : Match s (qx d u) (qq i t) := g.scale (At.two s).neg
  exact ⟨f,p,q,p.axis_at q l.2.2.1 l.2.2.2⟩

#print axioms eval_grid

end SP03.Series.JetSpot
end
