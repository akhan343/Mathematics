module
public import SP03.PlaneBound

/-! Local uniqueness of a central matrix from a regular square chart and a local reconstruction. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge.Plane
open Matrix


open Filter Topology
variable {m : ℕ} {U X Y : ComplexMat m} {A B E F : Frame m ℂ} {x : State m ℂ}


/-- One function captures *every* nearby rank-two centre, jointly in the datum and matrix. -/
def UniqueAt (U X : ComplexMat m) : Prop :=
  ∃ b : Coords m → ComplexMat m, ∀ᶠ p : Coords m × Coords m in 𝓝 (flat U,flat X),
    central (matrixOf p.1) (matrixOf p.2) → (matrixOf p.2).rank=2 → matrixOf p.2=b p.1

theorem local_function {ι : Type} [Fintype ι] {x : ι → ℂ}
    (H : Coords m → (ι → ℂ) → ι → ℂ)
    (smooth : ContDiff ℂ 1 (fun p : Coords m × (ι → ℂ) => H p.1 p.2))
    (reg : RegularAt (H (flat U)) x) :
    ∃ b : Coords m → ι → ℂ, ∀ᶠ p : Coords m × (ι → ℂ) in 𝓝 (flat U,x),
      H p.1 p.2=0 → p.2=b p.1 := by
  let G (p : Coords m × (ι → ℂ)) := (p.1,H p.1 p.2)
  let L := fderiv ℂ G (flat U,x)
  have sm : ContDiff ℂ 1 G := contDiff_fst.prodMk smooth
  have dd : HasStrictFDerivAt G L (flat U,x) := sm.hasStrictFDerivAt one_ne_zero
  have sur := lift_surj (F:=H) dd.hasFDerivAt reg
  have inj := LinearMap.ker_eq_bot.mpr (LinearMap.injective_iff_surjective.mpr
    (LinearMap.range_eq_top.mp sur))
  let e := ContinuousLinearEquiv.ofBijective L inj sur
  have de : HasStrictFDerivAt G (e : _ →L[ℂ] _) (flat U,x) := dd
  let b := de.localInverse G e (flat U,x)
  refine ⟨fun u => (b (u,0)).2,?_⟩
  filter_upwards [de.eventually_left_inverse] with p h t
  change b (p.1,H p.1 p.2) = p at h
  rw [t] at h
  exact congrArg Prod.snd h.symm

theorem projection_rank (r : X.rank=2) (k : Eᵀ*(X*F)=1) : X=(X*F)*(Xᵀ*E)ᵀ := by
  obtain ⟨P,Q,_,_,p,_,_⟩ := thin_factor X r
  have c : Qᵀ*F*(Eᵀ*P)=1 := by
    apply mul_eq_one_comm.mp
    rw [Matrix.mul_assoc,← Matrix.mul_assoc P,← p]
    exact k
  rw [transpose_mul,transpose_transpose,p]
  calc
    _ = P * (Qᵀ*F*(Eᵀ*P)) * Qᵀ := by rw [c,Matrix.mul_one]
    _ = _ := by simp only [Matrix.mul_assoc]

theorem matrix_i {ι : Type} [Fintype ι] [DecidableEq ι] {P : Matrix ι ι ℂ}
    (k : P.det≠0) : ContinuousAt Inv.inv P := by
  apply continuousAt_matrix_inv
  rw [Ring.inverse_eq_inv']
  exact continuousAt_inv₀ k

theorem c_matrix : Continuous (matrixOf (m:=m)) := by
  exact continuous_matrix fun i j => continuous_apply (i,j)

theorem tmul {α ι κ ν : Type} [Fintype κ] {l : Filter α}
    {P : α → Matrix ι κ ℂ} {Q : α → Matrix κ ν ℂ} {a b}
    (p : Tendsto P l (𝓝 a)) (q : Tendsto Q l (𝓝 b)) :
    Tendsto (fun t => P t * Q t) l (𝓝 (a*b)) :=
  ((continuous_fst.matrix_mul continuous_snd).tendsto (a,b)).comp (p.prodMk_nhds q)

theorem ttrans {α ι κ : Type} {l : Filter α} {P : α → Matrix ι κ ℂ} {a}
    (p : Tendsto P l (𝓝 a)) : Tendsto (fun t => (P t)ᵀ) l (𝓝 aᵀ) :=
  (continuous_id.matrix_transpose.tendsto a).comp p

theorem data_near :
    Tendsto (fun p : Coords m × Coords m => matrixOf p.1) (𝓝 (flat U,flat X)) (𝓝 U) ∧
    Tendsto (fun p : Coords m × Coords m => matrixOf p.2) (𝓝 (flat U,flat X)) (𝓝 X) :=
  ⟨by simpa only [Function.comp_def,matrix_flat] using
    ((c_matrix.comp continuous_fst).tendsto (flat U,flat X)),
   by simpa only [Function.comp_def,matrix_flat] using
    ((c_matrix.comp continuous_snd).tendsto (flat U,flat X))⟩

end SP03.Series.Gauge.Plane
end

