module
public import SP03.BoundaryExample

/-! Simultaneous persistence of eight different points on the hyperplane
at infinity, for the homogenized equations in the symmetry slice. -/
@[expose] public section
noncomputable section
namespace SP03.Boundary
open Matrix Filter Topology

abbrev Space := Coords 2 × Param
def F (u : Coords 2) := boundaryEq (matrixOf u)
def scale (p : Space) := weight (scores (matrixOf p.1) p.2) (true,true)

theorem e_smooth (i : Bool) (k : Idx 2) : ContDiff ℂ 1 (fun t => e t i k) := by
  cases i <;> rcases k with k|k <;> fin_cases k <;> simp [e] <;> fun_prop

theorem score_smooth (a : Pair) :
    ContDiff ℂ 1 (fun p : Space => scores (matrixOf p.1) p.2 a) := by
  have l (k) := (e_smooth a.1 k).comp (show ContDiff ℂ 1 (fun p : Space => p.2.1) by fun_prop)
  have r (k) := (e_smooth a.2 k).comp (show ContDiff ℂ 1 (fun p : Space => p.2.2) by fun_prop)
  simp only [Function.comp_def] at l r
  simp only [scores,tile,pairing,trace,diag_apply,Matrix.mul_apply,transpose_apply,
    vecMulVec_apply,matrixOf,of_apply]
  fun_prop

theorem weight_smooth (a : Pair) :
    ContDiff ℂ 1 (fun p : Space => weight (scores (matrixOf p.1) p.2) a) := by
  have h := score_smooth
  rcases a with ⟨a,b⟩
  cases a <;> cases b <;> simp only [weight] <;> fun_prop

set_option maxHeartbeats 800000 in
theorem smooth_F : ContDiff ℂ 1 (fun p : Space => F p.1 p.2) := by
  have l (i k) := (e_smooth i k).comp (show ContDiff ℂ 1 (fun p : Space => p.2.1) by fun_prop)
  have r (i k) := (e_smooth i k).comp (show ContDiff ℂ 1 (fun p : Space => p.2.2) by fun_prop)
  simp only [Function.comp_def] at l r
  have h := weight_smooth
  have first (a : Pair) :
      ContDiff ℂ 1 (fun p : Space => pairing (matrixOf p.1) (leftTile p.2 a)) := by
    simp only [leftTile,pairing,trace,diag_apply,Matrix.mul_apply,transpose_apply,
      vecMulVec_apply,matrixOf,of_apply]
    fun_prop
  have second (a : Pair) :
      ContDiff ℂ 1 (fun p : Space => pairing (matrixOf p.1) (rightTile p.2 a)) := by
    simp only [rightTile,pairing,trace,diag_apply,Matrix.mul_apply,transpose_apply,
      vecMulVec_apply,matrixOf,of_apply]
    fun_prop
  simp only [F,boundaryEq]
  apply ContDiff.prodMk
  · apply ContDiff.sum
    intro a _
    exact (h a).mul (first a)
  · apply ContDiff.sum
    intro a _
    exact (h a).mul (second a)

def HasEight (U : ComplexMat 2) : Prop :=
  ∃ y : Fin 8 → ComplexMat 2, Projective.Separated (fun k j => flat (y j) k) ∧
    ∀ i, AtInfinity U (y i)

theorem transfer {E V : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace E] [CompleteSpace V]
    (g : E → V → V) (r : E × V → ℂ) (u : E) (x : V) {W : Set V} (near : W ∈ 𝓝 x)
    (c : Continuous r) (nz : r (u,x) ≠ 0) (sm : ContDiff ℂ 1 (fun p : E × V => g p.1 p.2))
    (zero : g u x = 0) (reg : RegularAt (g u) x) :
    ∀ᶠ v in 𝓝 u, ∃ y ∈ W, r (v,y) ≠ 0 ∧ g v y = 0 := by
  let G (p : E × V) := (p.1,g p.1 p.2)
  have a : ContDiff ℂ 1 G := contDiff_fst.prodMk sm
  have d := a.hasStrictFDerivAt (x:=(u,x)) one_ne_zero
  have s := lift_surj (F:=g) d.hasFDerivAt reg
  have n : {p : E × V | p.2 ∈ W ∧ r p ≠ 0} ∈ 𝓝 (u,x) := by
    have a : ∀ᶠ p : E × V in 𝓝 (u,x), p.2 ∈ W := (continuous_snd.tendsto (u,x)) near
    have b : ∀ᶠ p : E × V in 𝓝 (u,x), r p ≠ 0 :=
      (c.tendsto (u,x)).eventually (isOpen_ne.eventually_mem nz)
    exact a.and b
  have hit := image_mem_map (m:=G) n
  have e : G (u,x) = (u,0) := Prod.ext rfl zero
  rw [d.map_nhds_eq_of_surj s,e] at hit
  have h : Continuous (fun w : E => (w,(0:V))) := continuous_id.prodMk continuous_const
  filter_upwards [(h.tendsto _).eventually_mem hit] with w hw
  obtain ⟨⟨v,y⟩,⟨hy,hn⟩,eq⟩ := hw
  obtain ⟨rfl,t⟩ := Prod.mk.inj (show (v,g v y) = (w,0) from eq)
  exact ⟨y,hy,hn,t⟩

theorem F_fixed : F (flat datum) = boundaryEq datum := rfl
theorem scale_fixed (i) : scale (flat datum,seed i) ≠ 0 := by
  simp only [scale,matrix_flat]
  exact (seed_properties i).2.2
theorem scale_continuous : Continuous scale := (weight_smooth (true,true)).continuous
theorem persist_boundary : ∀ᶠ u in 𝓝 (flat datum), HasEight (matrixOf u) := by
  let V (i : Signs) := {p : Param | ∀ j, i ≠ j → dist p (seed i) < dist p (seed j)}
  have nb (i) : V i ∈ 𝓝 (seed i) := by
    change ∀ᶠ p in 𝓝 (seed i), ∀ j, i ≠ j → dist p (seed i) < dist p (seed j)
    apply eventually_all.mpr
    intro j
    by_cases h : i = j
    · exact Eventually.of_forall fun _ ne => (ne h).elim
    have l : dist (seed i) (seed i) < dist (seed i) (seed j) := by
      rw [dist_self]; exact dist_pos.mpr (seed_injective.ne h)
    have t : ∀ᶠ p in 𝓝 (seed i), dist p (seed i) < dist p (seed j) :=
      (isOpen_lt (continuous_id.dist continuous_const)
        (continuous_id.dist continuous_const)).mem_nhds l
    exact t.mono fun _ e _ => e
  have all : ∀ᶠ u in 𝓝 (flat datum), ∀ i, ∃ p ∈ V i, scale (u,p) ≠ 0 ∧ F u p = 0 := by
    apply eventually_all.mpr
    intro i
    exact transfer F scale _ _ (nb i) scale_continuous (scale_fixed i) smooth_F
      (by rw [F_fixed]; exact seed_zero i) (by rw [F_fixed]; exact seed_regular i)
  filter_upwards [all] with u hu
  choose p hp hn hz using hu
  have inj : Function.Injective p := by
    intro i j eq
    by_contra h
    have t := hp i j h
    rw [eq] at t
    exact t.not_ge (hp j i (Ne.symm h)).le
  let t := (Fintype.equivFinOfCardEq (α:=Signs) (n:=8) (by decide)).symm
  let c i := weight (scores (matrixOf u) (p (t i)))
  exact ⟨_,separated_tiles (p ∘ t) (inj.comp t.injective) c (fun i => hn (t i)),
    fun i => weight_vanish (hz (t i))⟩

theorem eight_independent :
    ∃ u : Coords 2, AlgebraicIndependent ℚ u ∧ HasEight (matrixOf u) :=
  independent_near (flat datum) persist_boundary

end SP03.Boundary
end

