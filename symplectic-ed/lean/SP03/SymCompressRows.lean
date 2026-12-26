module
public import SP03.SymCompressAction

/-! Projected rows of the two orientations on the 32-variable chart.
The degree filtration retains every term of each row. Homogeneous degree
d after adjoining z corresponds to polynomials of degree at most d here. -/
@[expose] public section
noncomputable section
namespace SP03.SymmetricCut.Compressed
open Matrix Series Series.Gauge.Plane Series.Gauge.Plane.Pole
open PrimeFiber PrimeLift Compress Window MvPolynomial Module

set_option maxHeartbeats 2000000
variable {x : Params} (c : Chart (data x)) {d h : ℕ}

def read : Small →ₐ[ℂ] A x := (Q x).comp c.expand

theorem read_shrink (p : Pol4) : read c (c.shrink p) = Q x p := c.expand_shrink p

theorem read_project (p : Small) : read c (project32 c p) = anti x (read c p) := by
  rw [project_expand,read_shrink,project_cls]; rfl

theorem read_zero (p : Small) : read c p = 0 ↔ p ∈ c.reducedIdeal := by
  constructor
  · intro u
    have t := c.ideal_shrink _ (Ideal.Quotient.eq_zero_iff_mem.mp
      (show Ideal.Quotient.mk (PrimeFiber.ideal (data x)) (c.expand p)=0 from u))
    rwa [c.shrink_expand] at t
  exact c.ideal_expand p

def quadrics : Bool × Entry 4 → Small
  | (false,i) => c.rows i
  | (true,i) => c.shrink (T (equations (data x) i))

theorem quad_zero (i : Bool × Entry 4) : read c (quadrics c i) = 0 := by
  have k : Q x (equations (data x) i.2) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i.2,rfl⟩)
  rcases i with ⟨_|_,i⟩
  · exact (read_shrink c _).trans k
  change Q x (equations (data x) i) = 0 at k
  rw [quadrics,read_shrink,T_cls,k,map_zero]

theorem quad_relations : relations (quadrics c) = LinearMap.ker (read c).toLinearMap := by
  apply le_antisymm
  · have k : Ideal.span (Set.range (quadrics c)) ≤ c.reducedIdeal := by
      apply Ideal.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact (read_zero c _).mp (quad_zero c i)
    exact fun p hp => (read_zero c p).mpr (k hp)
  have k : c.reducedIdeal ≤ Ideal.span (Set.range (quadrics c)) := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact Ideal.subset_span ⟨(false,i),rfl⟩
  exact fun p hp => k ((read_zero c p).mp hp)

theorem T_preserve {p : Pol4} (hp : p ∈ words (Entry 4) ℂ d) :
    T p ∈ words (Entry 4) ℂ d := by
  suffices words (Entry 4) ℂ d ≤ (words (Entry 4) ℂ d).comap T.toLinearMap from this hp
  clear hp p
  induction d with
  | zero =>
    apply Submodule.span_le.mpr
    rintro q (rfl : q = 1)
    change T 1 ∈ words (Entry 4) ℂ 0
    rw [map_one]
    exact one_word 0
  | succ n ih =>
    apply grow_le
    · exact fun _ k => increasing _ (Nat.le_succ n) (ih k)
    intro i u k
    change T (X i * u) ∈ words (Entry 4) ℂ (n+1)
    rw [map_mul,TX]
    exact times (show T u ∈ words (Entry 4) ℂ n from ih k) _

theorem quad_degree (i : Bool × Entry 4) : quadrics c i ∈ words (Reduced 4) ℂ 2 := by
  rcases i with ⟨_|_,i⟩
  · exact c.preserve 2 (Thin.two_steps _ 0 i)
  exact c.preserve 2 (T_preserve (Thin.two_steps _ 0 i))

theorem row_degree {ρ : Type} {q : ρ → Small} (e : ∀ i, q i ∈ words (Reduced 4) ℂ d)
    (h : ℕ) : rows q h ≤ words (Reduced 4) ℂ (d+h) := by
  induction h with
  | zero =>
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact e i
  | succ h ih =>
    apply grow_le (ih.trans (increasing _ (Nat.le_succ _)))
    exact fun i _ k => times (ih k) i

def sector (d : ℕ) := (words (Reduced 4) ℂ d).map (project32 c)
def projectedRows (h : ℕ) := (rows (quadrics c) h).map (project32 c)

instance finite_sector (d : ℕ) : Module.Finite ℂ (sector c d) :=
  Module.Finite.iff_fg.mpr ((fg_words d).map _)

instance finite_projectedRows (h : ℕ) : Module.Finite ℂ (projectedRows c h) :=
  Module.Finite.iff_fg.mpr ((fg_rows h).map _)

theorem mono_sector : Monotone (sector c) :=
  fun _ _ t => Submodule.map_mono (increasing _ t)

theorem mono_projectedRows : Monotone (projectedRows c) :=
  fun _ _ t => Submodule.map_mono (increasing _ t)

theorem projectedRows_le (h : ℕ) : projectedRows c h ≤ sector c (2+h) :=
  Submodule.map_mono (row_degree (quad_degree c) h)

theorem sector_image (d : ℕ) : (sector c d).map (read c).toLinearMap = jointAt x d := by
  apply le_antisymm
  · rintro _ ⟨_,⟨p,hp,rfl⟩,rfl⟩
    change read c (project32 c p) ∈ jointAt x d
    rw [project_expand,read_shrink]
    exact projected_in (preserve_expand c _ hp)
  rw [← image]
  rintro _ ⟨_,⟨p,hp,rfl⟩,rfl⟩
  refine ⟨project32 c (c.shrink p),⟨_,c.preserve d hp,rfl⟩,?_⟩
  exact (congrArg (read c) (project_shrink c p)).trans (read_shrink c _)

theorem projectedRows_zero (h : ℕ) : projectedRows c h ≤ LinearMap.ker (read c).toLinearMap := by
  rintro _ ⟨p,hp,rfl⟩
  have k := rows_le (quadrics c) h hp
  rw [quad_relations] at k
  change read c p = 0 at k
  change read c (project32 c p) = 0
  simp only [read_project,k,anti,map_zero,sub_zero]

#print axioms sector_image
#print axioms projectedRows_zero
#print axioms projectedRows_le

end SP03.SymmetricCut.Compressed
end
