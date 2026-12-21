module
public import SP03.PlaneWitness

/-! Persistence of distinct matrices, allowing a different local chart at each matrix. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge.Plane
open Matrix


open Filter Topology
variable {m : ℕ} {E : Frame m ℂ} {U : ComplexMat m} {x : State m ℂ}

def Persists (U X : ComplexMat m) : Prop :=
  ∀ W ∈ 𝓝 (flat X), ∀ᶠ u in 𝓝 (flat U), ∃ Y : Centre (matrixOf u) 2, flat Y.val ∈ W

theorem Simple.regular (h : Simple E U x) : RegularAt (eq E U) x := by
  intro y
  have a := h.2
  rw [jac_det,← isUnit_iff_ne_zero,← LinearMap.isUnit_iff_isUnit_det] at a
  obtain ⟨g,v⟩ := isUnit_iff_exists_inv.mp a
  let z := g y
  have b : slope E U x z=y :=
    congrArg (fun f : Module.End ℂ (State m ℂ) => f y) v
  refine ⟨z,?_⟩
  simp_rw [expansion,b]
  have t := (((hasDerivAt_id' (0:ℂ)).pow 2).smul_const (sqPart z))
  simpa using! (line_deriv (eq E U x) y).add t

set_option maxHeartbeats 1200000 in
theorem smooth_eq (A : Frame m ℂ) :
    ContDiff ℂ 1 (fun p : Coords m × State m ℂ => eq A (matrixOf p.1) p.2) := by
  apply contDiff_pi.mpr
  intro i
  rcases i with (i|i)|(⟨j,l⟩|⟨j,l⟩)
  · fin_cases i <;> simp [eq,put,bal,take3,left,sndB,sndM,Matrix.mul_apply] <;> fun_prop
  · fin_cases i <;> simp [eq,put,bal,take3,right,fstA,fstM,Matrix.mul_apply] <;> fun_prop
  all_goals
    fin_cases l <;> simp [eq,put,join,line,part,symm,anti,left,right,fstA,fstM,sndB,sndM,
      Matrix.mul_apply, Fin.sum_univ_two,matrixOf] <;> fun_prop

theorem c_Z : Continuous (fun x : State m ℂ => flat (Z x)) := by
  apply continuous_pi
  intro i
  simp [flat,Z,Matrix.mul_apply,fstA,sndB,fstM,sndM]; fun_prop

theorem kept (h : Witness E U x) :
    ∀ᶠ y in 𝓝 x, (Eᵀ*fstA y).det ≠ 0 ∧ ((sndB y)ᵀ*sndB y).det ≠ 0 := by
  have a : Continuous (fun y : State m ℂ => (Eᵀ*fstA y).det) := by
    apply Continuous.matrix_det
    apply continuous_matrix; intro i j; simp [Matrix.mul_apply,fstA,fstM]; fun_prop
  have b : Continuous (fun y : State m ℂ => ((sndB y)ᵀ*sndB y).det) := by
    apply Continuous.matrix_det
    apply continuous_matrix; intro i j; simp [Matrix.mul_apply,sndB,sndM]; fun_prop
  exact (a.continuousAt.eventually_ne h.detA).and (b.continuousAt.eventually_ne h.detB)

theorem transport {ι : Type} [Fintype ι] {x : ι → ℂ}
    (F : Coords m → (ι → ℂ) → (ι → ℂ))
    (smooth : ContDiff ℂ 1 (fun p : Coords m × (ι → ℂ) => F p.1 p.2))
    (zero : F (flat U) x=0) (reg : RegularAt (F (flat U)) x)
    {P : (ι → ℂ) → Prop} (nb : ∀ᶠ y in 𝓝 x, P y) :
    ∀ᶠ u in 𝓝 (flat U), ∃ y, P y ∧ F u y=0 := by
  let G (p : Coords m × (ι → ℂ)) := (p.1,F p.1 p.2)
  have g : ContDiff ℂ 1 G := contDiff_fst.prodMk smooth
  have t := g.hasStrictFDerivAt (x:=(flat U,x)) one_ne_zero
  have r := lift_surj (F:=F) t.hasFDerivAt reg
  have p := image_mem_map (m:=G) ((continuous_snd.tendsto (flat U,x)).eventually nb)
  rw [t.map_nhds_eq_of_surj r,show G (flat U,x)=(flat U,0) by simp [G,zero]] at p
  have cont : Continuous (fun v : Coords m => (v,(0 : ι → ℂ))) := continuous_id.prodMk continuous_const
  filter_upwards [(cont.tendsto _).eventually_mem p] with u h
  obtain ⟨⟨v,y⟩,q,k⟩ := h
  change (v,F v y)=(u,0) at k
  obtain ⟨rfl,l⟩ := Prod.mk.inj k
  exact ⟨y,q,l⟩

theorem Witness.persists (h : Witness E U x) : Persists U (Z x) := by
  intro W n
  have k := transport (x:=x) (U:=U) (fun u => eq E (matrixOf u)) (smooth_eq E)
    (by rw [matrix_flat]; exact h.simple.1) (by rw [matrix_flat]; exact h.simple.regular)
    ((kept h).and ((c_Z.tendsto x).eventually_mem n))
  filter_upwards [k] with u y
  obtain ⟨z,⟨⟨b,c⟩,d⟩,l⟩ := y
  exact ⟨⟨_,root_centre l b c⟩,d⟩

theorem four_persists {d : Idx m → ℂ} (a : AlgebraicIndependent ℚ d)
    (v : Slice.Four.Matrices d) : Persists (diagonal d) v.val := by
  obtain ⟨A,B,l,n⟩ := v.property.2.1
  let x := Slice.encoded (diagonal d) v.val A B l
  have g : Slice.Good (diagonal d) x := n.good v.property.1
  have e : Slice.matrix x=v.val := n.matrix _
  obtain ⟨S,b⟩ := Slice.Four.occupied_of_rows (x:=x) (by rw [e]; exact v.property.2.2)
  have h := ((Slice.Four.oriented S).exact a).2 ⟨x,b,g.zero⟩
  have z : Continuous (fun y : Slice.Four.X m => flat (Slice.matrix y)) := by
    apply continuous_pi
    intro i; simp [flat,Slice.matrix,Matrix.mul_apply,fstM,sndM,Slice.vec]; fun_prop
  intro W k
  rw [← e] at k
  have t := transport (x:=x) (U:=diagonal d) (fun u => polys (Slice.rows 2 (matrixOf u)))
    (Slice.Four.smooth_system matrixOf (fun i j => by simp [matrixOf]; fun_prop))
    (by rw [matrix_flat]; exact g.zero) (by rw [matrix_flat]; exact h.2.2.regular)
    ((Slice.Four.clear_near (x:=x) h.1.1).and ((z.tendsto x).eventually_mem k))
  filter_upwards [t] with u q
  obtain ⟨y,⟨c,r⟩,l⟩ := q
  have p := Slice.Four.clear_good c l
  exact ⟨⟨_,p.central,p.normal.rank⟩,r⟩

end SP03.Series.Gauge.Plane
end

