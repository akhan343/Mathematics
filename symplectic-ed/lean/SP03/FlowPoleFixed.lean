module
public import SP03.CaseFlowThrough

/-! Uniform fixed-point lifting of polynomial systems over an arbitrary order-two Hahn tail. -/
@[expose] public section
noncomputable section
namespace SP03.Series.DiagPhase.FlowPole
open Matrix DiagonalLoss
set_option maxHeartbeats 2000000

/-- The same parameter serves all four rates. -/
def root : F := HahnSeries.single (1/12 : ℚ) 1

/-- The variable none is the parameter, left variables form the tail and
right variables form the unknown correction. -/
abbrev Var := Option (Entry 4 ⊕ Entry 4)
abbrev Poly := MvPolynomial Var ℂ
abbrev Block := Mat 4 Poly

def read (A Y : HF) : Var → F
  | none => root
  | some (.inl i) => A i.1 i.2
  | some (.inr i) => Y i.1 i.2

def plug (A Y : HF) : Poly →+* F :=
  MvPolynomial.eval₂Hom HahnSeries.C (read A Y)

def atMat (A Y : HF) (P : Block) := (plug A Y).mapMatrix P

variable {A X Y : HF} {p : ℚ}

theorem root_order : Lower (1/12) root :=
  fun _ l => HahnSeries.coeff_single_of_ne l.ne

theorem root_low : Lower 0 root := fun q l => root_order q (by linarith)

theorem stays (a : low 0 A) (x : low 0 X) (i : Var) : Lower 0 (read A X i) := by
  rcases i with _|⟨i,j⟩|⟨i,j⟩
  · exact root_low
  · exact a i j
  exact x i j

theorem congruent (A : HF) (xy : low p (X-Y)) (i : Var) :
    Lower p (read A X i - read A Y i) := by
  rcases i with _|⟨i,j⟩|⟨i,j⟩
  · simp [read,Lower]
  · simp [read,Lower]
  exact xy i j

theorem poly_low (a : low 0 A) (x : low 0 X) (P : Poly) :
    Lower 0 (plug A X P) := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    rw [plug,MvPolynomial.eval₂Hom_C]
    intro q l
    exact HahnSeries.coeff_single_of_ne l.ne
  | add _ _ h k =>
    rw [map_add]
    intro q l
    rw [HahnSeries.coeff_add,h q l,k q l,add_zero]
  | mul_X _ i h =>
    rw [map_mul,show plug A X (MvPolynomial.X i)=read A X i from MvPolynomial.eval₂Hom_X' _ _ _]
    simpa only [add_zero] using h.mul (stays a x i)

theorem poly_diff (a : low 0 A) (x : low 0 X) (y : low 0 Y)
    (xy : low p (X-Y)) (P : Poly) :
    Lower p (plug A X P - plug A Y P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [plug,Lower]
  | add _ _ h k =>
    rw [map_add,map_add,add_sub_add_comm]
    intro q l
    rw [HahnSeries.coeff_add,h q l,k q l,add_zero]
  | mul_X Q i h =>
    have u := h.mul (stays a x i)
    have v := (poly_low a y Q).mul (congruent A xy i)
    rw [add_zero] at u
    rw [zero_add] at v
    rw [map_mul,map_mul,show plug A X (MvPolynomial.X i)=read A X i from MvPolynomial.eval₂Hom_X' _ _ _,
      show plug A Y (MvPolynomial.X i)=read A Y i from MvPolynomial.eval₂Hom_X' _ _ _]
    rw [show plug A X Q * read A X i - plug A Y Q * read A Y i =
        (plug A X Q - plug A Y Q) * read A X i + plug A Y Q * (read A X i - read A Y i)
        by ring]
    intro q l
    rw [HahnSeries.coeff_add,u q l,v q l,add_zero]

theorem scaled (a : low 0 A) (x : low 0 X) (P : Block) :
    low (1/12) (root • atMat A X P) :=
  fun i j => by
    have h := root_order.mul (poly_low a x (P i j))
    rw [add_zero] at h
    exact h

theorem scaled_diff (a : low 0 A) (x : low 0 X) (y : low 0 Y)
    (xy : low p (X-Y)) (P : Block) :
    low (1/12+p) (root • atMat A X P - root • atMat A Y P) := by
  rw [← scalar_minus]
  exact fun i j => root_order.mul (poly_diff a x y xy (P i j))

def equation (A : HF) (P : Block) (Y : HF) := Y-root • atMat A Y P

theorem normalized (a : low 0 A) (P : Block) :
    SimpleAt (equation A P) 0 (LinearMap.id : Module.End ℂ M) := by
  refine ⟨?_,?_,Function.bijective_id⟩
  · intro X x
    have h := scaled a x.1 P
    exact ⟨x.1.sub (h.mono (by norm_num)),by
      rw [equation,part_sub,x.2,low_iff.mp h _ (by norm_num),sub_zero]⟩
  intro X Y x y q _ xy
  rw [equation,equation,sub_sub_sub_comm,part_sub,low_iff.mp (scaled_diff a x.1 y.1 xy P)
    q (by linarith),sub_zero]
  rfl

/-- The normalized correction is unique among solutions reducing to zero. -/
theorem correction (a : low 0 A) (P : Block) :
    ∃! Y : HF, over 0 Y ∧ Y=root • atMat A Y P := by
  simpa only [equation,sub_eq_zero] using (normalized a P).lift

end SP03.Series.DiagPhase.FlowPole
end
