module
public import SP03.SmallScalar

/-! Rewriting a pole in a projective chart. The two scalars are kept distinct. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Small
open Matrix
variable {m : ℕ} {K : Type} [Field K] {A V : Mat m K} {c d : K}
    {U Z : ComplexMat m} {X : Mat m F} {k : F} {z : ℂ}

structure Side (V A : Mat m K) (c d : K) : Prop where
  gram : sharp A * A = c • (1 : Mat m K)
  polar : base A + d • bracket A V = 0
  linear : even (bracket A V)=0

structure Both (V A : Mat m K) (c d : K) : Prop where
  right : Side V A c d
  left : Side Vᵀ Aᵀ c d

theorem Side.rescale (h : Side V A c d) (t : K) :
    Side V (t • A) (t*(t*c)) (t*d) := by
  refine ⟨?_,?_,?_⟩
  · rw [sharp_smul,Matrix.smul_mul,Matrix.mul_smul,h.gram,smul_smul,smul_smul,_root_.mul_assoc]
  · have e := congrArg (fun B => t • t • B) h.polar
    simp only [smul_add,smul_zero] at e
    rw [base,rot_smul,br_scale,br_smul,br_scale,
      show (t*d) • t • bracket A V=t • t • d • bracket A V by
        rw [smul_smul,smul_smul,smul_smul,show t*d*t=t*t*d by ring]]
    exact e
  rw [br_scale,even,rot_smul,← smul_add,← even,h.linear,smul_zero]

theorem Both.rescale (h : Both V A c d) (t : K) :
    Both V (t • A) (t*(t*c)) (t*d) :=
  ⟨h.right.rescale t,by rw [transpose_smul]; exact h.left.rescale t⟩

theorem oriented [CharZero K] {s : K} (n : s ≠ 0)
    (h : critical (s • V) (flipJ A)) : Side V A 1 s :=
  ⟨by rw [one_smul,sharp_sp.mp (raw_iff.mp h).1],(raw_iff.mp h).2,(forced n h).1⟩

theorem two_sides [CharZero K] {s : K} (n : s ≠ 0)
    (h : critical (s • V) (flipJ A)) : Both V A 1 s := by
  have e := transpose_branch h
  rw [transpose_smul,show (flipJ A)ᵀ=flipJ Aᵀ by simp [flipJ,Matrix.mul_assoc]] at e
  exact ⟨oriented n h,oriented n e⟩

def square : F := parameter * parameter
def Branch (U : ComplexMat m) (X : Mat m F) (k : F) :=
  Both (datum U) X (square * k * k) (square * k)

theorem to_branch (h : critical (scale (datum U)) (flipJ X)) (k : F) :
    Branch U (k • scale X) k := by
  have u := (two_sides (V:=datum U) nonzero h).rescale (k*parameter)
  rw [show k*parameter*(k*parameter*1)=square*k*k by unfold square; ring,
    show k*parameter*parameter=square*k by unfold square; ring,← smul_smul] at u
  exact u

theorem Side.initial_zero (h : Side (datum U) X (square*k*k) (square*k))
    (x : initial 0 X Z) (a : At 0 k z) : Side U Z 0 0 := by
  have v := At.twice.times a
  rw [add_zero,one_mul,← square] at v
  have w := v.times a
  rw [add_zero] at w
  have g := (x.adj.right x).2
  rw [h.gram,((w.early (by norm_num : (0:ℚ)<2)).right initial.one).2] at g
  have b := x.br (initial.const U)
  have f := ((x.br x.rotate).plus ((v.early (by norm_num : (0:ℚ)<2)).right b)).2
  rw [← base,h.polar,part_zero] at f
  have l := b.even'.2
  rw [h.linear,part_zero] at l
  exact ⟨g.symm,f.symm,l.symm⟩

theorem initial.transp (x : initial 0 X Z) : initial 0 Xᵀ Zᵀ :=
  ⟨x.1.tr,by rw [part_transpose,x.2]⟩

theorem cone_point (h : Branch U X k) (x : initial 0 X Z) (a : At 0 k z) : Both U Z 0 0 :=
  ⟨h.right.initial_zero x a,Side.initial_zero (U:=Uᵀ) h.left x.transp a⟩

theorem data_sub (A B : ComplexMat m) : datum (A-B)=datum A-datum B :=
  map_sub (HahnSeries.C : ℂ →+* F).mapMatrix _ _
theorem data_add (A B : ComplexMat m) : datum (A+B)=datum A+datum B :=
  map_add (HahnSeries.C : ℂ →+* F).mapMatrix _ _
theorem zero_scale (B : Mat m F) : (0:F) • B = 0 := by
  ext i j; rw [Matrix.smul_apply,smul_eq_mul,zero_mul]; rfl

theorem data_side (s : Side U Z 0 0) : Side (datum U) (datum Z) 0 0 := by
  have b (A B : ComplexMat m) : datum (bracket A B)=bracket (datum A) (datum B) := by
    simp only [bracket,data_adj,data_mul,data_sub]
  have r (A : ComplexMat m) : datum (rot A) = rot (datum A) := by
    rw [rot,rot,← zero_sub,data_sub,data_nil,data_flip,zero_sub]
  have g := s.gram
  have f := s.polar
  rw [zero_smul] at g
  rw [zero_smul,add_zero] at f
  refine ⟨by rw [zero_scale,← data_adj,← data_mul,g,data_nil],?_,?_⟩
  · rw [zero_scale,add_zero,base,← r,← b,← base,f,data_nil]
  rw [even,← b,← r,← data_add,← even,s.linear,data_nil]

theorem constant_branch (h : Both U Z 0 0) : Branch U (datum Z) 0 := by
  rw [Branch,mul_zero,mul_zero]
  exact ⟨data_side h.right,data_side h.left⟩

end SP03.Series.Small
end
