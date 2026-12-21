module
public import SP03.FourPersist
public import SP03.Conjugacy
public import Mathlib.Topology.Instances.Matrix

/-! The open conditions persist and are preserved by field isomorphisms. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge.Slice.Four
open Matrix
variable {m : ℕ} {R : Type} [CommRing R]

open Filter Topology
variable {d : Idx m → ℂ} {x : X m} {n : Fin 4 → Idx m}
def Clear (x : X m) := point x 0 ≠ 0 ∧ point x 1 ≠ 0 ∧ point x 0 ≠ point x 1

theorem clear_good {U : ComplexMat m} (c : Clear x) (z : polys (rows 2 U) x = 0) : Good U x := by
  rw [roots_iff]
  refine ⟨⟨?_,?_⟩,z⟩
  · rw [isUnit_iff_ne_zero,det_diagonal,Finset.prod_ne_zero_iff]
    intro i _
    fin_cases i
    · exact c.1
    · exact c.2.1
  · intro i j e
    rw [isUnit_iff_ne_zero,sub_ne_zero]
    fin_cases i <;> fin_cases j
    · exact False.elim (e rfl)
    · exact c.2.2
    · exact Ne.symm c.2.2
    · exact False.elim (e rfl)

theorem cp (i : Fin 4) : Continuous (fun v : X m => point v i) := by
  fin_cases i <;> simp [point,par] <;> fun_prop

theorem cr (i : Idx m) (j : Fin 4) : Continuous (fun v : X m => readV v i j) := by
  cases i <;> fin_cases j <;>
    simp [readV,(J_apply _ _ _).1,(J_apply _ _ _).2,vec,fstM,sndM] <;> fun_prop

theorem clear_near (h : Clear x) : ∀ᶠ y in 𝓝 x, Clear y :=
  ((cp 0).continuousAt.eventually_ne h.1).and
    (((cp 1).continuousAt.eventually_ne h.2.1).and ((isOpen_ne_fun (cp 0) (cp 1)).mem_nhds h.2.2))

set_option maxHeartbeats 800000 in
theorem nice_near (h : Nice n d (point x) (readV x)) :
    ∀ᶠ y in 𝓝 (d,x), Nice n y.1 (point y.2) (readV y.2) := by
  have u (j) : Continuous (fun y : (Idx m → ℂ) × X m => point y.2 j) :=
    (cp j).comp continuous_snd
  have s (i j) : Continuous (fun y : (Idx m → ℂ) × X m => readV y.2 i j) :=
    (cr i j).comp continuous_snd
  have g : Continuous (fun v : X m => (spanMat (readV v ∘ n)).det) := by
    apply Continuous.matrix_det
    apply continuous_matrix
    intro i j
    fin_cases j
    · exact (cr (n i) 0).pow 2
    · exact (cr (n i) 1).pow 2
    · exact (cr (n i) 0).mul (cr (n i) 1)
    · exact (cr (n i) 2).mul (cr (n i) 3)
  refine ((continuous_snd.tendsto (d,x)).eventually (clear_near h.1)).and ?_
  refine ((continuous_snd.tendsto (d,x)).eventually (g.continuousAt.eventually_ne h.2.1)).and ?_
  apply Eventually.and
  · apply eventually_all.mpr
    intro j
    obtain ⟨a,b,c,k⟩ := h.2.2.1 j
    have l (i) : Continuous (fun y : (Idx m → ℂ) × X m => y.1 i) := by fun_prop
    refine ((l _).continuousAt.eventually_ne a).and (((l _).continuousAt.eventually_ne b).and
      (Eventually.and ?_ ((s _ _).continuousAt.eventually_ne k)))
    exact (((u 2).mul (l _)).add (((u 3).mul (l _)).mul (u 1))).continuousAt.eventually_ne c
  · apply eventually_all.mpr
    intro i
    by_cases e : i ∈ Set.range n
    · exact Eventually.of_forall fun _ k => (k e).elim
    have b : Continuous (fun y : (Idx m → ℂ) × X m => F (y.1 i) (y.1 i.swap) (point y.2)) := by
      unfold F
      fun_prop
    have k : ∀ᶠ y in 𝓝 (d,x), F (y.1 i) (y.1 i.swap) (point y.2) ≠ 0 := by
      apply (b.continuousAt (x:=(d,x))).eventually_ne
      exact h.2.2.2 i e
    filter_upwards [k] with y t
    exact fun _ => t

theorem nice_map (f : ℂ ≃+* ℂ) (h : Nice n d (point x) (readV x)) :
    Nice n (f ∘ d) (point (f ∘ x)) (readV (f ∘ x)) := by
  have g (i) : readV (f ∘ x) i=f ∘ readV x i := map_read f.toRingHom x i
  have t : spanMat (readV (f ∘ x) ∘ n)=(spanMat (readV x ∘ n)).map f := by
    ext i j
    exact congrFun ((congrArg row (g _)).trans (row_map f.toRingHom _)) j
  have w : point (f ∘ x)=f ∘ point x := map_points f.toRingHom _
  unfold Nice
  rw [w,t]
  refine ⟨?_,?_,?_,?_⟩
  · simpa [map_ne_zero_iff _ f.injective] using h.1
  · change (f.toRingHom.mapMatrix (spanMat (readV x ∘ n))).det ≠ 0
    rw [← RingHom.map_det]
    exact (map_ne_zero_iff _ f.injective).mpr h.2.1
  · intro j
    rw [g]
    simp only [Active,Function.comp_apply,← map_mul,← map_add,map_ne_zero_iff _ f.injective]
    exact h.2.2.1 j
  · intro i e
    exact (show F _ _ _ = f (F (d i) (d i.swap) (point x)) from map_F f.toRingHom _ _ _) ▸
      (map_ne_zero_iff _ f.injective).mpr (h.2.2.2 i e)

theorem valid_map (f : ℂ ≃+* ℂ) (h : Valid d (point x) (readV x)) :
    Valid (f ∘ d) (point (f ∘ x)) (readV (f ∘ x)) := by
  have l : (diagonal d).map f.toRingHom=diagonal (f ∘ d) := by
    ext
    simp [diagonal_apply,apply_ite f]
  rw [valid_iff] at h ⊢
  funext i
  have t := sys_map f.toRingHom (J m ℂ) (diagonal d) x i
  rw [map_J,l,h,Pi.zero_apply,map_zero] at t
  exact t.symm

end SP03.Series.Gauge.Slice.Four
end
