module
public import SP03.FlowRayField
public import SP03.FlowRayMap
public import SP03.FlowRayOrbit
public import SP03.FlowRayCut

/-! Transport of a single certified leading term per type to all signed velocities. -/
@[expose] public section
noncomputable section
namespace SP03.Series.DiagPhase.FlowPole
open Matrix DiagonalLoss BoundaryRoute Gauge.Plane.Pole
set_option maxHeartbeats 2500000
variable {d : I → ℂ} {V : M}

variable {W : M}

theorem fixes_chart (f : ℂ ≃ₐ[constants d] ℂ) : CutFixed d f.toRingEquiv :=
  ⟨Matrix.ext fun i j => on_constants f (.inr (.inr 0,(i,j))),
    Matrix.ext fun i j => on_constants f (.inr (.inr 1,(i,j))),
    Matrix.ext fun i j => on_constants f (.inr (.inr 2,(i,j)))⟩

theorem FreeRay.matching (h : FreeRay d V) (k : FreeRay d W) :
    ∃ f : ℂ ≃ₐ[constants d] ℂ, f.toRingEquiv.mapMatrix V = W := by
  obtain ⟨f,t⟩ := conjugate_over h k
  exact ⟨f,Matrix.ext fun i j => t (i,j)⟩

theorem FreeRay.acted (h : FreeRay d V) (g : Mask) (o e : Bool) :
    FreeRay d (velocity g o e V) := velocity_independent h g o e

def FixedExample (d : I → ℂ) (i : Kind) :=
  ∃ V, FreeRay d V ∧ Hit (ray d V) (rateL (rep i)) (standard d i)

theorem all_fixed (h : FreeRay d V) (b : ∀ i, FixedExample d i) :
    Six d (ray d V) := by
  intro i g o e
  obtain ⟨W,w,k⟩ := b i
  obtain ⟨f,p⟩ := w.matching (h.acted g o e)
  have m := k.map_ray f.toRingEquiv (fun j => on_constants f (.inl j))
  rwa [source_ray,← p,← fix_standard f i]

def MovingTerm (d : I → ℂ) (V : M) (u : ℂ) :=
  Hit (ray d V) (-1) (AlgBridge.chart d Complex.I 1 u)

theorem move_term {u : ℂ} (v : MovingTerm d V u)
    (f : ℂ ≃ₐ[constants d] ℂ) (m : f.toRingEquiv.mapMatrix V = W) :
    MovingTerm d W (f u) := by
  have t := Hit.map_ray f.toRingEquiv (fun j => on_constants f (.inl j)) v
  rw [m,map_chart (fixes_chart f)] at t
  exact t

def MovingExample (d : I → ℂ) :=
  ∃ V u, FreeRay d V ∧ SimpleCut d V u ∧ MovingTerm d V u

theorem moving_one_at (h : FreeRay d V) (b : MovingExample d) :
    ∃ u, SimpleCut d V u ∧ MovingTerm d V u := by
  obtain ⟨W,u,w,k,t⟩ := b
  obtain ⟨f,m⟩ := w.matching h
  have l := (map_simpleCut (fixes_chart f) W u).mp k
  rw [m] at l
  exact ⟨f u,l,move_term t f m⟩

theorem all_moving (h : FreeRay d V) (w : FreeRay d W)
    (b : ∀ u, SimpleCut d W u → MovingTerm d W u) : OneConic d (ray d V) V := by
  intro o e t u c
  obtain ⟨f,m⟩ := w.matching (h.acted (normalMask t) o e)
  obtain ⟨v,rfl⟩ := f.surjective u
  have p := map_simpleCut (fixes_chart f) W v
  rw [m] at p
  rw [source_ray]
  exact move_term (b _ (p.mpr c)) f m

theorem roots_exhaust {a b r u v w : ℂ} (n : a ≠ 0) (t : u ≠ v)
    (p : u^2*a+2*u*b+r=0) (q : v^2*a+2*v*b+r=0) (h : w^2*a+2*w*b+r=0) :
    w=u ∨ w=v := by
  have g : (u-v)*((u+v)*a+2*b)=0 := by linear_combination p-q
  have x := (mul_eq_zero.mp g).resolve_left (sub_ne_zero.mpr t)
  have y : (w-u)*(w-v)*a=0 := by linear_combination h-p-(w-u)*x
  simpa only [mul_eq_zero,sub_eq_zero] using (mul_eq_zero.mp y).resolve_right n

end SP03.Series.DiagPhase.FlowPole
end
