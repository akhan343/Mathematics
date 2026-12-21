module
public import SP03.FlowFreeOrbitClass
public import SP03.FanBranch
public import SP03.PartialBlocks

/-! Persistence and transfer of finite families of free order-32 orbits, starting at arbitrary diagonal data. -/
@[expose] public section
noncomputable section
namespace SP03.Triple.FourSplit.FlowFreeOrbit
open Matrix Matching Filter Topology
set_option maxHeartbeats 1400000

variable {n : ℕ} {d₀ d : Idx 4 → ℂ} {X : ComplexMat 4}

/-- Local solution of the original square critical equations on the diagonal slice. -/
theorem local_good (p : Good d₀ X) :
    ∃ Y : (Idx 4 → ℂ) → ComplexMat 4, Y d₀=X ∧ ContinuousAt Y d₀ ∧
      ∀ᶠ d in 𝓝 d₀, Good d (Y d) := by
  obtain ⟨g,z,h,f,_⟩ := branch_at (F:=fullSystem) (Fan.smooth 4)
    ((full_zero (flat (diagonal d₀)) (flat X)).mpr p.1)
    (regular_of_surj (LinearMap.surjective_of_injective p.2))
  let A (d : Idx 4 → ℂ) := flat (diagonal d)
  let Y (d : Idx 4 → ℂ) := matrixOf (g (A d))
  have y : Y d₀=X := congrArg matrixOf z
  have a : Continuous A := (Fan.cv_flat _).comp (Fan.cv_diag _)
  have v : ContinuousAt Y d₀ := Series.Gauge.Plane.c_matrix.continuousAt.comp
    (f:=g ∘ A) (h.continuousAt.comp (f:=A) a.continuousAt)
  have u := near_regular (Fan.cv_diag 4).continuousAt v (by rw [y]; exact p.2)
  refine ⟨Y,y,v,?_⟩
  filter_upwards [(a.tendsto d₀).eventually f,u] with d t j
  exact ⟨(full_zero (A d) (g (A d))).mp t,j⟩

def Witness (d : Idx 4 → ℂ) (n : ℕ) :=
  ∃ X : Fin n → ComplexMat 4, (∀ i, Good d (X i)) ∧
    (∀ i, ∀ j : Fin 3, X i (.inl 0) (.inl j.succ) ≠ 0) ∧
    (∀ i, X i (.inl 0) (.inr 3) ≠ 0) ∧
    Function.Injective (fun p : Fin n × Bool => (spot (X p.1) p.2)^2)

theorem persists (k : Witness d₀ n) : ∀ᶠ d in 𝓝 d₀, Witness d n := by
  obtain ⟨X,g,h,b,s⟩ := k
  choose Y y c w using fun i => local_good (g i)
  have at_entry (i) (j l : Idx 4) : ContinuousAt (fun d => Y i d j l) d₀ :=
    continuousAt_pi.mp (continuousAt_pi.mp (c i) j) l
  have active : ∀ᶠ d in 𝓝 d₀, ∀ i, ∀ j : Fin 3, Y i d (.inl 0) (.inl j.succ) ≠ 0 := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    apply (at_entry _ _ _).eventually_ne
    rw [y]; exact h i j
  have border : ∀ᶠ d in 𝓝 d₀, ∀ i, Y i d (.inl 0) (.inr 3) ≠ 0 := by
    refine eventually_all.mpr fun i => ?_
    apply (at_entry _ _ _).eventually_ne
    rw [y]; exact b i
  let F (p : Fin n × Bool) (d : Idx 4 → ℂ) := (spot (Y p.1 d) p.2)^2
  have u (p) : ContinuousAt (F p) d₀ := by
    rcases p with ⟨i,t⟩
    cases t <;> exact (at_entry _ _ _).pow 2
  have distinct : ∀ᶠ d in 𝓝 d₀, ∀ p q, p ≠ q → F p d ≠ F q d := by
    refine eventually_all.mpr fun p => eventually_all.mpr fun q => ?_
    by_cases e : p=q
    · exact Eventually.of_forall fun _ a => (a e).elim
    have ne : F p d₀ ≠ F q d₀ := by simp only [F,y]; exact s.ne e
    exact ((u p |>.sub (u q)).eventually_ne (sub_ne_zero.mpr ne)).mono
      (fun _ d _ => sub_ne_zero.mp d)
  filter_upwards [eventually_all.mpr w,active,border,distinct] with d j a t e
  exact ⟨fun i => Y i d,j,a,t,fun _ _ q => by_contra fun v => e _ _ v q⟩

theorem transport (f : ℂ ≃+* ℂ) (e : ∀ i, f (d₀ i) = d i) (k : Witness d₀ n) :
    Witness d n := by
  obtain ⟨X,g,h,b,s⟩ := k
  refine ⟨fun i => (X i).map f,fun i => Matching.transfer f e (g i),
    fun i j => (map_ne_zero_iff f f.injective).mpr (h i j),
    fun i => (map_ne_zero_iff f f.injective).mpr (b i),?_⟩
  have r (i) (t : Bool) : spot ((X i).map f) t = f (spot (X i) t) := by cases t <;> rfl
  intro p q a
  apply s
  apply f.injective
  simpa only [r,map_pow] using a

theorem transfer (k : Witness d₀ n) (v : AlgebraicIndependent ℚ d) : Witness d n := by
  obtain ⟨u,c,t⟩ := independent_near d₀ (persists k)
  obtain ⟨f,e⟩ := Series.conjugate c v
  exact transport f e t

/-- Only the starting data d₀ and the initial solutions need to be certified.
The quotient at the target data uses the unmodified action of order 32. -/
theorem lower (X : Fin n → ComplexMat 4) (g : ∀ i, Good d₀ (X i))
    (h : ∀ i, ∀ j : Fin 3, X i (.inl 0) (.inl j.succ) ≠ 0)
    (b : ∀ i, X i (.inl 0) (.inr 3) ≠ 0)
    (s : Function.Injective (fun p : Fin n × Bool => (spot (X p.1) p.2)^2))
    (v : AlgebraicIndependent ℚ d) : n ≤ Census32.Z d := by
  obtain ⟨Y,r,a,t,w⟩ := transfer (d₀:=d₀) (n:=n) ⟨X,g,h,b,s⟩ v
  exact specialize Y r a t w

theorem lower_signed (X : Fin n → ComplexMat 4) (g : ∀ i, Good d₀ (X i))
    (h : ∀ i, ∀ j : Fin 3, X i (.inl 0) (.inl j.succ) ≠ 0)
    (b : ∀ i, X i (.inl 0) (.inr 3) ≠ 0)
    (s : ∀ p q : Fin n × Bool, p ≠ q →
      spot (X p.1) p.2 ≠ spot (X q.1) q.2 ∧ spot (X p.1) p.2 ≠ -spot (X q.1) q.2)
    (v : AlgebraicIndependent ℚ d) : n ≤ Census32.Z d := by
  refine lower X g h b ?_ v
  intro p q k
  by_contra e
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp k).elim (s p q e).1 (s p q e).2

#print axioms lower
#print axioms lower_signed

end SP03.Triple.FourSplit.FlowFreeOrbit

