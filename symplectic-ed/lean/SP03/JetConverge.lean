module
public import SP03.JetWalk

/-! Hahn convergence of field embeddings on scalars and matrices. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Jet
open Matrix DiagonalLoss BoundaryRoute Gauge.Plane.Pole
set_option maxHeartbeats 2000000
variable {m : ℕ} {d : Idx m → ℂ} {V : ComplexMat m} {p q a b : ℚ} {U W X Y : Mat m F}

open Filter
variable {x y : F} {s t : ℕ → F} {f : ℕ → F →+* F} {g : F →+* F}

abbrev sc : F →+* Mat 1 F := Matrix.scalar (Idx 1)
abbrev pt : Idx 1 := .inl 0
theorem sc_low : low q (sc x) ↔ Lower q x := by
  constructor
  · intro h
    simpa [sc,Matrix.scalar_apply,Lower] using h pt pt
  · intro h i j
    by_cases u : i=j
    · subst j
      simpa [sc,Matrix.scalar_apply,Lower] using h
    simp [sc,Matrix.scalar_apply,u]

theorem scalar_bound (x : F) : ∃ q, Lower q x := by
  obtain ⟨q,e⟩ := has_bound (sc x)
  exact ⟨q,sc_low.mp e⟩

def Converges (s : ℕ → F) (x : F) := Tends (fun n => sc (s n)) (sc x)

theorem conv_iff : Converges s x ↔ ∀ q : ℚ, ∀ᶠ n in atTop, Lower q (s n-x) := by
  simp only [Converges,Tends,← map_sub,sc_low]

theorem Converges.const (x : F) : Converges (fun _ => x) x := Tends.const _

theorem Converges.eq (h : Converges s x) (j : Converges t y)
    (e : ∀ n, s n=t n) : x=y :=
  sc.injective (Tends.equal h j (fun n => congrArg sc (e n)))

theorem Converges.sub (h : Converges s x) (j : Converges t y) :
    Converges (fun n => s n - t n) (x-y) := by
  simpa only [Converges,map_sub] using Tends.sub h j

theorem Converges.mul (h : Converges s x) (j : Converges t y) :
    Converges (fun n => s n * t n) (x*y) := by
  simpa only [Converges,map_mul] using Tends.mul h j

theorem Converges.stable (v : Converges s x) (h : ∀ n, Lower a (s n-y)) :
    Lower a (x-y) := by
  obtain ⟨n,e⟩ := (conv_iff.mp v a).exists
  apply sc_low.mp
  have k := (sc_low.mpr (h n)).sub (sc_low.mpr e)
  rwa [← map_sub,sub_sub_sub_cancel_left] at k

theorem complete (ha : 0 < a) (e : ∀ n : ℕ, Lower (q+a+n*a) (s (n+1)-s n)) :
    ∃ x, Converges s x := by
  have l (n : ℕ) : low (q+a+n*a) (sc (s (n+1))-sc (s n)) := by
    rw [← map_sub]
    exact sc_low.mpr (e n)
  obtain ⟨A,c,_⟩ := (affine (q+a) ha).assemble (X:=fun n => sc (s n)) l
  refine ⟨A pt pt,conv_iff.mpr fun r => ?_⟩
  filter_upwards [c r] with n h
  simpa [sc,Matrix.scalar_apply,Lower] using h pt pt

theorem assemble_hom (ha : 0 < a) (e : Steps a f) :
    ∃ g : F →+* F, ∀ x, Converges (fun n => f n x) (g x) := by
  have l (x : F) : ∃ y, Converges (fun n => f n x) y := by
    obtain ⟨q,h⟩ := scalar_bound x
    exact complete ha (e h)
  choose g h using l
  have sub (x y : F) : g (x-y)=g x-g y :=
    (h _).eq ((h x).sub (h y)) fun _ => map_sub _ _ _
  refine ⟨{ toFun := g
            map_one' := (h _).eq (.const _) fun _ => map_one _
            map_zero' := (h _).eq (.const _) fun _ => map_zero _
            map_mul' := fun x y => (h _).eq ((h x).mul (h y)) fun _ => map_mul _ _ _
            map_add' := fun x y => ?_ },h⟩
  have k := sub (x+y) y
  rwa [add_sub_cancel_right,eq_sub_iff_add_eq,eq_comm] at k

theorem on_matrix (c : ∀ x, Converges (fun n => f n x) (g x)) (U : Mat m F) :
    Tends (fun n => (f n).mapMatrix U) (g.mapMatrix U) := by
  intro r
  exact eventually_all.mpr fun i => eventually_all.mpr fun j => conv_iff.mp (c (U i j)) r

#print axioms assemble_hom

end SP03.Series.Jet
end
