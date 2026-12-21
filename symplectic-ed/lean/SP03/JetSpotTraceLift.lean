module
public import SP03.JetSpotTraceFlow
public import SP03.JetSpotTraceTests
public import SP03.JetSpotOrdinary

/-! Four independent trace contacts by lifting zeros in distinct residue discs. -/
@[expose] public section
noncomputable section
namespace SP03.Series.JetSpot.Trace
open Matrix JetFrame
set_option maxHeartbeats 3500000

open JetFrame.TraceFlow
variable {s : Place} {i t : K} {u : ℂ} {d : Idx 4 → ℂ}
structure Evaluates (s : Place) (d : Idx 4 → ℂ) (i : K) : Prop where
  point : ∀ j, At s (d j) (sample j)
  imag : At s Complex.I i
  sign : i=4 ∨ i=13

theorem eval_grid (w : Evaluates s d i) (l : safe i t) (r : At s u t) :
    Match s (fx d u) (ff i t) ∧ Fits s (px d u) (grid i t) ∧
    Match s (qx d u) (qq i t) := by
  have m : Match s (aD d*bD d) prod := by
    rw [product_eq]
    exact Match.diag fun j => (w.point (.inl j)).mul (w.point (.inr j))
  have y : Match s (aD d*aD d+bD d*bD d) squares := by
    rw [sum_eq]
    exact Match.diag fun j => ((w.point (.inl j)).pow 2).add ((w.point (.inr j)).pow 2)
  obtain ⟨a,b⟩ := on_columns l.1 ((At.one s).sub (r.pow 2))
    (w.imag.mul ((At.one s).add (r.pow 2))) ((At.two s).mul r)
  have f : Match s (fx d u) (ff i t) := (a.tr.mul m).mul a
  have g := f.inv l.2
  have p : Fits s (px d u) (grid i t) := fit_reduced w.imag m y a b g
  have q : Match s (qx d u) (qq i t) := g.scale (At.two s).neg
  exact ⟨f,p,q⟩


def trig (d : Idx 4 → ℂ) (u : ℂ) := (px d u 1 1).trace

theorem on_disc (w : Evaluates s d i) (h : safe i t) {x : ℂ} (e : Disc s t x) :
    UnitAt s (1-x^2) ∧ UnitAt s (fx d x).det := by
  obtain ⟨r,b,c⟩ : ∃ r, At s x r ∧ safe i r := by
    rcases e with u|u
    · exact ⟨_,u,h⟩
    exact ⟨_,u,(check i w.sign).1.1⟩
  obtain ⟨f,_,_⟩ := eval_grid w c b
  exact ⟨⟨_,(At.one s).sub (b.pow 2),c.1⟩,⟨_,f.det,c.2⟩⟩

theorem safe_trig (w : Evaluates s d i) (h : safe i t) : Safe s t (trig d) := by
  have j := fun x e => on_disc w h (x:=x) e
  obtain ⟨a,b⟩ := safe_columns (fun x e => (j x e).1)
  have f : SafeM s t (fx d) := (a.tr.mul (SafeM.const _)).mul a
  have g : SafeM s t (sx d) := f.inv fun x e => (j x e).2
  have k : SafeGrid s t (px d) := safe_reduced Complex.I a b g
  exact (k 1 1).trace

theorem lift_trig (f : Full s) (w : Evaluates s d i) (h : good i t) :
    ∃ z, At s z t ∧ trig d z=0 := by
  obtain ⟨l,e⟩ := (check i w.sign).1
  refine (safe_trig w h.1).lift f ?_ ⟨_,((eval_grid w l (At.coeff s 2)).2.1 1 1).trace,e⟩
  rw [← h.2.2]
  exact ((eval_grid w h.1 (At.coeff s t)).2.1 1 1).trace

structure Contact (d : Idx 4 → ℂ) (u : ℂ) : Prop where
  chart : 1-u^2≠0
  detF : (fx d u).det≠0
  det : (px d u 1 1).det≠0
  trace : (px d u 1 1).trace=0
  slope : (spinDir (px d u) (qx d u) 1 1).trace≠0
  linear : lin (px d u) (qx d u)≠0
  quadratic : quad (px d u) (qx d u)≠0
  radial : TraceFlow.radial (px d u) (qx d u)≠0

theorem lift_contact (f : Full s) (w : Evaluates s d i) (h : good i t) (j : tests i t) :
    ∃ z, At s z t ∧ Contact d z := by
  obtain ⟨z,r,k⟩ := lift_trig f w h
  obtain ⟨b,c,q⟩ := eval_grid w h.1 r
  obtain ⟨u,x,y,p⟩ := j
  have l := h.2.1
  exact ⟨z,r,((At.one s).sub (r.pow 2)).ne h.1.1,b.det.ne h.1.2,
    (c 1 1).det.ne l,k,((c.spin_dir q 1 1).trace).ne u,(c.t_lin q l u).ne x,
    (c.t_quad q l u).ne y,(c.t_radial q l u y).ne p⟩

theorem four (a : AlgebraicIndependent ℚ d) :
    ∃ z : Fin 4 → ℂ, Function.Injective z ∧ ∀ j, Contact d (z j) := by
  obtain ⟨s,f,k⟩ := full_place a sample
  obtain ⟨i,w⟩ : ∃ i, Evaluates s d i := by
    rcases imaginary s with e|e
    · exact ⟨4,k,e,.inl rfl⟩
    exact ⟨13,k,e,.inr rfl⟩
  choose z r t using fun j => lift_contact f w ((check i w.sign).2 j) (checks i w.sign j)
  refine ⟨z,?_,t⟩
  intro j l h
  exact angles_inj ((r j).same (h.symm ▸ r l))

#print axioms four

end SP03.Series.JetSpot.Trace
end
