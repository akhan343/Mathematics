module
public import SP03.PlaneSpectrum

/-! The four-cell calculation counts a single nearby matrix per normalized orbit. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge.Plane
open Matrix


open Filter Topology
variable {m : ℕ} {U X Y : ComplexMat m} {A B E F : Frame m ℂ} {x : State m ℂ}


/-- Applying the implicit function theorem to the change of frame removes
the auxiliary variable under a joint neighbourhood condition. -/
theorem drop_move {d : Fin 2 → ℂ} (k : Slice.Normal X A B d) (f : X*F=A)
    (P : Coords m × Coords m → Pair ℂ → Prop)
    (s : ∀ᶠ w : (Coords m × Coords m) × Pair ℂ in 𝓝 ((flat U,flat X),0), P w.1 w.2) :
    ∀ᶠ p : Coords m × Coords m in 𝓝 (flat U,flat X),
      ∃ q, P p q ∧ retune F (matrixOf p.2) q=0 := by
  rw [nhds_prod_eq,eventually_prod_iff] at s
  obtain ⟨R,r,S,t,h⟩ := s
  have l := transport (x:=(0:Pair ℂ)) (U:=X) (fun z => retune F (matrixOf z)) (retune_smooth F)
    (by rw [matrix_flat]; exact retune_zero k f)
    (by rw [matrix_flat]; exact retune_regular k f) t
  filter_upwards [r,(continuous_snd.tendsto (flat U,flat X)).eventually l] with p a b
  obtain ⟨q,i,j⟩ := b
  exact ⟨q,h a i,j⟩

abbrev Joint (m : ℕ) := (Coords m × Coords m) × Pair ℂ
def here (w : Joint m) := matrixOf w.1.2
def side (F : Frame m ℂ) (w : Joint m) := here w*F*move w.2
def other (F : Frame m ℂ) (w : Joint m) := (here w)ᵀ*side F w
def stateAt (F : Frame m ℂ) (w : Joint m) :=
  Slice.encoded (matrixOf w.1.1) (here w) (side F w) (other F w) (diagGram (other F w))

theorem nearby_input {d : Fin 2 → ℂ} (k : Slice.Normal X A B d) (f : X*F=A) (U : ComplexMat m) :
    Tendsto (fun w : Joint m => (w.1.1,stateAt F w)) (𝓝 ((flat U,flat X),0))
      (𝓝 (flat U,Slice.encoded U X A B d)) ∧
    ∀ᶠ w : Joint m in 𝓝 ((flat U,flat X),0),
      IsUnit (diagonal (diagGram (other F w))).det ∧ Function.Injective (diagGram (other F w)) := by
  let l := 𝓝 ((flat U,flat X),(0:Pair ℂ))
  have u := continuous_fst.tendsto ((flat U,flat X),(0:Pair ℂ))
  have h : Tendsto here l (𝓝 X) := (data_near (U:=U)).2.comp u
  have g : Continuous (side F) := by
    have v : Continuous move := by
      apply continuous_matrix; intro i j; fin_cases i <;> fin_cases j <;> simp [move] <;> fun_prop
    exact (((c_matrix.comp (continuous_snd.comp continuous_fst)).matrix_mul
      continuous_const).matrix_mul (v.comp continuous_snd))
  have a : Tendsto (side F) l (𝓝 A) := by
    simpa only [side,here,matrix_flat,move_zero,Matrix.mul_one,f] using
      g.tendsto ((flat U,flat X),(0:Pair ℂ))
  have b : Tendsto (other F) l (𝓝 B) := by
    have o := tmul (ttrans h) a
    rw [show Xᵀ*A=B by rw [k.prod,transpose_mul,transpose_transpose,Matrix.mul_assoc,
      k.norm,Matrix.mul_one]] at o
    exact o
  have t := normal_limit ((data_near (U:=U)).1.comp u) h a b k
  exact ⟨((continuous_fst.tendsto (flat U,flat X)).comp u).prodMk_nhds t,normal_open b k⟩

theorem nearby_normal (w : Joint m) (F : Frame m ℂ)
    (z : retune F (here w) w.2=0) (r : (here w).rank=2)
    (v : IsUnit (diagonal (diagGram (other F w))).det ∧ Function.Injective (diagGram (other F w))) :
    Slice.Normal (here w) (side F w) (other F w) (diagGram (other F w)) := by
  obtain ⟨a,b⟩ := tuned (a:=side F w) (b:=other F w) z
  refine ⟨?_,a,b,v.1,v.2⟩
  have t : here w * (F*move w.2)=side F w := (Matrix.mul_assoc _ _ _).symm
  have p := projection_rank (E:=side F w) (F:=F*move w.2) r (by rw [t,a])
  rw [t] at p
  exact p

theorem regular_unique {d : Fin 2 → ℂ} (k : Slice.Normal X A B d)
    (g : RegularAt (polys (Slice.rows 2 U)) (Slice.encoded U X A B d)) : UniqueAt U X := by
  obtain ⟨b,e⟩ := local_function (U:=U) (x:=Slice.encoded U X A B d)
    (fun u => polys (Slice.rows 2 (matrixOf u)))
    (Slice.Four.smooth_system matrixOf (fun i j => by simp [matrixOf]; fun_prop))
    (by rw [matrix_flat]; exact g)
  let F := B*(diagonal d)⁻¹
  have f : X*F=A := by
    rw [k.prod,Matrix.mul_assoc,show Bᵀ*F=1 from back_pair k.left,Matrix.mul_one]
  obtain ⟨t,h⟩ := nearby_input k f U
  let P (w : Joint m) := (IsUnit (diagonal (diagGram (other F w))).det ∧
    Function.Injective (diagGram (other F w))) ∧
    (polys (Slice.rows 2 (matrixOf w.1.1)) (stateAt F w)=0 → stateAt F w=b w.1.1)
  have v := drop_move (U:=U) k f (fun p q => P (p,q)) (h.and (t.eventually e))
  refine ⟨Slice.matrix ∘ b,?_⟩
  filter_upwards [v] with p y
  obtain ⟨q,⟨j,r⟩,w⟩ := y
  intro c h
  have a := nearby_normal (p,q) F w h j
  exact (a.matrix (matrixOf p.1)).symm.trans (congrArg Slice.matrix (r (a.good c).zero))

theorem four_unique {d : Idx m → ℂ} (a : AlgebraicIndependent ℚ d)
    (v : Slice.Four.Matrices d) : UniqueAt (diagonal d) v.val := by
  obtain ⟨A,B,l,n⟩ := v.property.2.1
  let x := Slice.encoded (diagonal d) v.val A B l
  have g : Slice.Good (diagonal d) x := n.good v.property.1
  have e : Slice.matrix x=v.val := n.matrix _
  obtain ⟨S,b⟩ := Slice.Four.occupied_of_rows (x:=x) (by rw [e]; exact v.property.2.2)
  have h := ((Slice.Four.oriented S).exact a).2 ⟨x,b,g.zero⟩
  exact regular_unique n h.2.2.regular

end SP03.Series.Gauge.Plane
end

