module
public import SP03.PlaneNormalize
public import SP03.PlaneIsolation

/-! Continuity of the normalized encoding and the open spectral conditions. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge.Plane
open Matrix


open Filter Topology
variable {m : ℕ} {U X Y : ComplexMat m} {A B E F : Frame m ℂ} {x : State m ℂ}


variable {α : Type} {l : Filter α} {d : Fin 2 → ℂ}
def diagGram (B : Frame m ℂ) := (Bᵀ * B).diag
def normalInput (U X : ComplexMat m) (A B D : Frame m ℂ) : Slice.Four.X m :=
  Sum.elim (Slice.pack (diagGram B) (mult A ((U-X)*B)) (mult D ((U-X)ᵀ*A))) (join A B)

set_option maxHeartbeats 800000 in
theorem normal_c :
    Continuous (fun p : (ComplexMat m × ComplexMat m) × (Frame m ℂ × Frame m ℂ) × Frame m ℂ =>
      normalInput p.1.1 p.1.2 p.2.1.1 p.2.1.2 p.2.2) := by
  apply continuous_pi
  rintro (⟨i,j⟩|i)
  · simp only [normalInput,Sum.elim_inl,Slice.pack]
    split_ifs <;> simp [mult,diagGram,Matrix.mul_apply] <;> fun_prop
  · rcases i with i|i <;> simp [normalInput,join,line] <;> fun_prop

set_option maxHeartbeats 900000 in
theorem normal_limit {u z : α → ComplexMat m} {a b : α → Frame m ℂ}
    (hu : Tendsto u l (𝓝 U)) (hz : Tendsto z l (𝓝 X)) (ha : Tendsto a l (𝓝 A))
    (hb : Tendsto b l (𝓝 B)) (k : Slice.Normal X A B d) :
    Tendsto (fun t => Slice.encoded (u t) (z t) (a t) (b t) (diagGram (b t))) l
      (𝓝 (Slice.encoded U X A B d)) := by
  have g : diagGram B=d := by rw [diagGram,k.gram,diag_diagonal]
  have f : Tendsto (fun t => diagonal (diagGram (b t))) l (𝓝 (diagonal d)) := by
    have w : Continuous (fun C : Frame m ℂ => diagonal (diagGram C)) := by
      apply continuous_matrix
      intro i j; simp [diagGram,diagonal_apply,Matrix.mul_apply]; split_ifs <;> fun_prop
    simpa only [g,Function.comp_def] using (w.tendsto B).comp hb
  have q := (normal_c (m:=m)).tendsto ((U,X),(A,B),B*(diagonal d)⁻¹)
  rw [show normalInput U X A B (B*(diagonal d)⁻¹)=Slice.encoded U X A B d from by
    simp only [normalInput,g,Slice.encoded]] at q
  have t := q.comp ((hu.prodMk_nhds hz).prodMk_nhds
    ((ha.prodMk_nhds hb).prodMk_nhds (tmul hb (t_inv f (isUnit_iff_ne_zero.mp k.reg)))))
  simpa only [Function.comp_def,normalInput,Slice.encoded] using t

theorem normal_open {b : α → Frame m ℂ} (hb : Tendsto b l (𝓝 B))
    (k : Slice.Normal X A B d) :
    ∀ᶠ t in l, IsUnit (diagonal (diagGram (b t))).det ∧ Function.Injective (diagGram (b t)) := by
  have g : diagGram B=d := by rw [diagGram,k.gram,diag_diagonal]
  have c : Continuous (diagGram (m:=m)) :=
    continuous_matrix_diag.comp (continuous_id.matrix_transpose.matrix_mul continuous_id)
  have f : Continuous (fun C : Frame m ℂ => diagonal (diagGram C)) := by
    apply continuous_matrix
    intro i j; simp [diagGram,diagonal_apply,Matrix.mul_apply]; split_ifs <;> fun_prop
  have r := eventually_det ((f.tendsto B).comp hb)
    (show (diagonal (diagGram B)).det ≠ 0 by rw [g]; exact isUnit_iff_ne_zero.mp k.reg)
  have y : ∀ᶠ t in l, ∀ i j, i ≠ j → diagGram (b t) i ≠ diagGram (b t) j := by
    apply eventually_all.mpr; intro i
    apply eventually_all.mpr; intro j
    by_cases e : i=j
    · exact Eventually.of_forall fun _ h => (h e).elim
    have s : Continuous (fun C : Frame m ℂ => diagGram C i - diagGram C j) :=
      ((continuous_apply _).comp c).sub ((continuous_apply _).comp c)
    have n : diagGram B i - diagGram B j ≠ 0 := by rw [g]; exact sub_ne_zero.mpr (k.sep.ne e)
    exact (hb.eventually (s.continuousAt.eventually_ne n)).mono fun _ a _ => sub_ne_zero.mp a
  filter_upwards [r,y] with t v w
  exact ⟨isUnit_iff_ne_zero.mpr v,fun i j eq => by by_contra a; exact w i j a eq⟩

end SP03.Series.Gauge.Plane
end

