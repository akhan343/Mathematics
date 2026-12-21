module
public import SP03.JetSpotEval
public import SP03.JetSpotSafeGrid
public import SP03.JetSpotSpin
public import SP03.JetSpotEight

/-! Eight distinct complex stationary angles lifted through the rational trace function. -/
@[expose] public section
noncomputable section
namespace SP03.Series.JetSpot
open Matrix JetFrame
set_option maxHeartbeats 3500000

variable {s : Place} {i t : K} {u : ℂ} {d : Idx 4 → ℂ}

theorem on_disc (w : Evaluates s d i) (h : safe i t) {x : ℂ} (e : Disc s t x) :
    UnitAt s (1-x^2) ∧ UnitAt s (fx d x).det ∧
    UnitAt s ((px d x 1 1).det * (px d x 1 1).trace) := by
  obtain ⟨r,b,c⟩ : ∃ r, At s x r ∧ safe i r := by
    rcases e with u|u
    · exact ⟨_,u,h⟩
    exact ⟨_,u,(control w.sign).1⟩
  obtain ⟨f,k,_,_⟩ := eval_grid w c b
  exact ⟨⟨_,(At.one s).sub (b.pow 2),c.1⟩,⟨_,f.det,c.2.1⟩,
    ⟨_,(k 1 1).det.mul (k 1 1).trace,mul_ne_zero c.2.2.1 c.2.2.2⟩⟩

theorem safe_columns (h : ∀ x, Disc s t x → UnitAt s (1-x^2)) :
    SafeM s t nx ∧ SafeM s t vx := by
  have x : Safe s t (fun r => 1-r^2) := by
    simp only [sq]
    exact (Safe.const _).sub (Safe.id.mul Safe.id)
  have y : Safe s t (fun r => Complex.I*(1+r^2)) := by
    simp only [sq]
    exact (Safe.const _).mul ((Safe.const _).add (Safe.id.mul Safe.id))
  have z : Safe s t (fun r => 2*r) := (Safe.const _).mul Safe.id
  have h' (r) (e : Disc s t r) : UnitAt s (2*(1-r^2)) :=
    UnitAt.mul ⟨_,At.two s,by decide +kernel⟩ (h r e)
  have h'' (r) (e : Disc s t r) : UnitAt s (2*(1-r^2)*(1-r^2)) :=
    (h' r e).mul (h r e)
  have g : Safe s t (fun r => 2*(1-r^2)) := (Safe.const _).mul x
  constructor
  · intro i j
    fin_cases i <;> fin_cases j
    · exact Safe.const 1
    · exact Safe.const 0
    · exact Safe.const 0
    · exact x.neg
    · exact z.neg.div x h
    · exact y.neg
    · exact y.div x h
    exact z.neg
  intro i j
  fin_cases i <;> fin_cases j
  · exact Safe.const (1/2)
  · exact Safe.const 0
  · exact Safe.const 0
  · exact (Safe.const (-1)).div g h'
  · exact z.div g h'
  · exact y.div (g.mul x) h''
  · exact y.neg.div g h'
  exact z.div (g.mul x) h''

theorem safe_angle (w : Evaluates s d i) (h : safe i t) : Safe s t (angle d) := by
  have j := fun x e => on_disc w h (x:=x) e
  obtain ⟨a,b⟩ := safe_columns (fun x e => (j x e).1)
  have f : SafeM s t (fx d) := (a.tr.mul (SafeM.const _)).mul a
  have g : SafeM s t (sx d) := f.inv fun x e => (j x e).2.1
  have k : SafeGrid s t (px d) := safe_reduced Complex.I a b g
  exact k.angle (g.scale (Safe.const _)) (fun x e => (j x e).2.2)

theorem lift_angle (f : Full s) (w : Evaluates s d i) (h : good i t) :
    ∃ z, At s z t ∧ angle d z=0 := by
  obtain ⟨l,e⟩ := control w.sign
  refine (safe_angle w h.1).lift f ?_ ⟨_,(eval_grid w l (At.coeff s 2)).2.2.2,e⟩
  rw [← h.2.1]
  exact (eval_grid w h.1 (At.coeff s t)).2.2.2

structure Station (d : Idx 4 → ℂ) (u : ℂ) : Prop where
  chart : 1-u^2≠0
  detF : (fx d u).det≠0
  det : (px d u 1 1).det≠0
  trace : (px d u 1 1).trace≠0
  stationary : angle d u = 0
  skew : spinSkew (px d u) (qx d u)≠0
  slope : spinSlope (px d u) (qx d u)≠0

theorem lift_station (f : Full s) (w : Evaluates s d i) (h : good i t) :
    ∃ z, At s z t ∧ Station d z := by
  obtain ⟨z,r,k⟩ := lift_angle f w h
  obtain ⟨b,c,q,_⟩ := eval_grid w h.1 r
  obtain ⟨e,l⟩ := c.spin_at q h.1.2.2.1 h.1.2.2.2
  exact ⟨z,r,((At.one s).sub (r.pow 2)).ne h.1.1,b.det.ne h.1.2.1,
    (c 1 1).det.ne h.1.2.2.1,(c 1 1).trace.ne h.1.2.2.2,k,
    e.ne h.2.2.1,l.ne h.2.2.2⟩

theorem eight (a : AlgebraicIndependent ℚ d) :
    ∃ z : Fin 8 → ℂ, Function.Injective z ∧ ∀ j, Station d (z j) := by
  obtain ⟨s,f,k⟩ := full_place a sample
  obtain ⟨i,w⟩ : ∃ i, Evaluates s d i := by
    rcases imaginary s with e|e
    · exact ⟨4,k,e,.inl rfl⟩
    exact ⟨13,k,e,.inr rfl⟩
  choose z r t using fun j => lift_station f w (check_all i w.sign j)
  refine ⟨z,?_,t⟩
  intro j l h
  exact angles_inj ((r j).same (h.symm ▸ r l))

#print axioms safe_angle
#print axioms eight

end SP03.Series.JetSpot
end
