module
public import SP03.PlaneReturn

/-! Each regular frame witness gives exactly one nearby matrix branch. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge.Plane
open Matrix


open Filter Topology
variable {m : ℕ} {U X Y : ComplexMat m} {A B E F : Frame m ℂ} {x : State m ℂ}


variable {α : Type} {l : Filter α}

theorem t_inv {P : α → Sq 2 ℂ} {s} (p : Tendsto P l (𝓝 s)) (b : s.det≠0) :
    Tendsto (fun a => (P a)⁻¹) l (𝓝 s⁻¹) := (matrix_i b).tendsto.comp p

theorem eventually_det {P : α → Sq 2 ℂ} {s} (p : Tendsto P l (𝓝 s)) (b : s.det≠0) :
    ∀ᶠ i in l, (P i).det ≠ 0 :=
  p.eventually (continuous_id.matrix_det.continuousAt.eventually_ne b)

set_option maxHeartbeats 1400000 in
theorem t_back {u z : α → ComplexMat m} {a b : α → Frame m ℂ}
    (hu : Tendsto u l (𝓝 U)) (hz : Tendsto z l (𝓝 X)) (ha : Tendsto a l (𝓝 A))
    (hb : Tendsto b l (𝓝 B)) (k : (Bᵀ*B).det≠0) (E : Frame m ℂ) :
    Tendsto (fun t => back E (u t) (z t) (a t) (b t)) l (𝓝 (back E U X A B)) := by
  let p (t : (ComplexMat m × ComplexMat m) ×
      (Frame m ℂ × Frame m ℂ) × Frame m ℂ) : State m ℂ :=
    put (codePair t.2.1.2 (mult E ((t.1.1-t.1.2)*t.2.1.2)))
      (codePair t.2.1.1 (mult t.2.2 ((t.1.1-t.1.2)ᵀ*t.2.1.1))) t.2.1.1 t.2.1.2
  have c : Continuous p := by
    apply continuous_pi
    rintro ((i|i)|i)
    · fin_cases i <;> simp [p,put,codePair,mult,Matrix.mul_apply] <;> fun_prop
    · fin_cases i <;> simp [p,put,codePair,mult,Matrix.mul_apply] <;> fun_prop
    · rcases i with i|i <;> simp [p,put,join,line] <;> fun_prop
  exact (c.tendsto _).comp ((hu.prodMk_nhds hz).prodMk_nhds
    ((ha.prodMk_nhds hb).prodMk_nhds (tmul hb (t_inv (tmul (ttrans hb) hb) k))))

theorem Witness.unique (w : Witness E U x) : UniqueAt U (Z x) := by
  let D := adjointFrame (sndB x)
  have g : Z x*D=fstA x := by
    rw [Z,Matrix.mul_assoc,show (sndB x)ᵀ*D=1 from back_pair (adj_left w.detB),Matrix.mul_one]
  have v := (normals w.simple.1 w.detA).1
  have i : Eᵀ*(Z x*D)=1 := by rw [g,v]
  have k : (Z x)ᵀ*E=sndB x := by
    rw [Z,transpose_mul,transpose_transpose,Matrix.mul_assoc,back_pair v,Matrix.mul_one]
  let f (Y : ComplexMat m) := D * (Eᵀ*(Y*D))⁻¹
  have n : (Eᵀ*(Z x*D)).det ≠ 0 := by rw [i,det_one]; exact one_ne_zero
  let W := 𝓝 (flat U,flat (Z x))
  let z (p : Coords m × Coords m) := matrixOf p.2
  have hu := (data_near (U:=U) (X:=Z x)).1
  have hz : Tendsto z W (𝓝 (Z x)) := data_near.2
  have e : Tendsto (fun p => Eᵀ*(z p*D)) W (𝓝 (Eᵀ*(Z x*D))) :=
    tmul tendsto_const_nhds (tmul hz tendsto_const_nhds)
  have ha : Tendsto (fun p => z p*f (z p)) W (𝓝 (fstA x)) := by
    have t := tmul hz (tmul (tendsto_const_nhds (x:=D)) (t_inv e n))
    rw [i,inv_one,Matrix.mul_one,g] at t
    exact t
  have hb : Tendsto (fun p => (z p)ᵀ*E) W (𝓝 (sndB x)) := by
    rw [← k]; exact tmul (ttrans hz) tendsto_const_nhds
  have t := t_back hu hz ha hb w.detB E
  rw [back_self w] at t
  obtain ⟨b,h⟩ := local_function (U:=U) (x:=x)
    (fun u => eq E (matrixOf u)) (smooth_eq E) (by rw [matrix_flat]; exact w.simple.regular)
  refine ⟨Z ∘ b,?_⟩
  have y := ((continuous_fst.tendsto (flat U,flat (Z x))).prodMk_nhds t).eventually h
  filter_upwards [y,eventually_det e n,eventually_det (tmul (ttrans hb) hb) w.detB]
    with p l q j
  intro c r
  have norm : Eᵀ*(z p*f (z p))=1 := by
    unfold f
    rw [← Matrix.mul_assoc (z p),← Matrix.mul_assoc Eᵀ,
      mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr q)]
  have s := projection_rank (X:=z p) r norm
  exact s.trans (congrArg Z (l (back_eq (X:=z p) c s norm j)))

end SP03.Series.Gauge.Plane
end

