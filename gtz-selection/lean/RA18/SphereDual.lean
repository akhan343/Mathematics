module
public import RA18.SphereCap
@[expose] public section

/-! Dual matrices in the packed six-entry convention used by the checker. -/
open Matrix Finset RA18.NearTetra

namespace RA18.Sphere.Fixed
set_option maxHeartbeats 1600000
set_option linter.style.longLine false

structure Dual where
  c : Array6
  τ : ℤ

def Dual.N (d : Dual) : IM :=
  let a := half*exactI (d.c 3)
  let b := half*exactI (d.c 4)
  let c := half*exactI (d.c 5)
  ![![exactI (d.c 0),c,b],![c,exactI (d.c 1),a],![b,a,exactI (d.c 2)]]

noncomputable def Dual.M (d : Dual) : Mat :=
  let a := (2:ℝ)⁻¹*val (d.c 3)
  let b := (2:ℝ)⁻¹*val (d.c 4)
  let c := (2:ℝ)⁻¹*val (d.c 5)
  !![val (d.c 0),c,b;c,val (d.c 1),a;b,a,val (d.c 2)]

def Dual.dotI (d : Dual) (P : IM) : I :=
  exactI (d.c 0)*P 0 0+exactI (d.c 1)*P 1 1+exactI (d.c 2)*P 2 2+
    exactI (d.c 3)*P 1 2+exactI (d.c 4)*P 0 2+exactI (d.c 5)*P 0 1

noncomputable def Dual.dot (d : Dual) (P : Mat) : ℝ :=
  val (d.c 0)*P 0 0+val (d.c 1)*P 1 1+val (d.c 2)*P 2 2+
    val (d.c 3)*P 1 2+val (d.c 4)*P 0 2+val (d.c 5)*P 0 1

def invCtrl (r : IB) (i j k : Idx) : IM :=
  let p := ctrl r.x i
  let q := ctrl r.y j
  let u := ctrl r.z k
  scale (invI (denI p q u)) (adjI p q u)

def controlRange (r : IB) (f : IM → I) : I :=
  gather3 fun i => gather fun j k => f (invCtrl r i j k)

def Dual.lb (d : Dual) (r : IB) := (controlRange r d.dotI).lo
def Dual.metricOK (d : Dual) (r : IB) :=
  let lb := d.lb r
  controlsI r (fun M => decide (lb ≤ (d.dotI M).lo))

def Dual.U (d : Dual) (r : IB) (t : IT) :=
  (gather fun i j => d.dotI (raw t i j)*invI (normI r t i j)).hi

def Dual.g (d : Dual) (is4 : Bool) (r : IB) (t : IT) : Array6 :=
  ![d.c 0,d.c 1,d.c 2,if is4 then d.U r t else d.τ,d.τ,d.τ]

def Dual.wallI (d : Dual) (r : IB) := subM d.N (scale (exactI d.τ) (material r))

lemma Dual.symm (d : Dual) : d.Mᵀ=d.M := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

lemma Dual.fits (d : Dual) : Fits d.N d.M := by
  intro i j
  fin_cases i <;> fin_cases j <;> first | exact hold_exact _ | exact hhalf.mul (hold_exact _)

lemma Dual.eval (d : Dual) {N : IM} {M : Mat} (h : Fits N M) : Holds (d.dotI N) (d.dot M) :=
  ((((((hold_exact _).mul (h 0 0)).add ((hold_exact _).mul (h 1 1))).add
    ((hold_exact _).mul (h 2 2))).add ((hold_exact _).mul (h 1 2))).add
      ((hold_exact _).mul (h 0 2))).add ((hold_exact _).mul (h 0 1))

lemma Dual.trace (d : Dual) {M : Mat} (h : Mᵀ=M) : d.dot M = (d.M*M).trace := by
  have he (i j : Idx) : M j i=M i j := congrArg (fun A : Mat => A i j) h
  simp [Dual.dot,Dual.M,Matrix.trace,Fin.sum_univ_three,vecMul,dotProduct]
  rw [he 0 1,he 0 2,he 1 2]
  ring

lemma Dual.polar (d : Dual) (u v : Vec) : d.dot (outer u v)=form d.M u v := by
  rw [pair_eq d.symm]
  simp [Dual.dot,Dual.M]
  ring

theorem Dual.metric_ok (d : Dual) {r : IB} (he : d.metricOK r=true) :
    AtControls (box r) (fun M => val (d.lb r) ≤ (d.M*M).trace) := by
  dsimp only [Dual.metricOK] at he
  refine controlsI_sound he (fun N M hf hs ht => ?_)
  rw [← d.trace hs]
  exact (val_le.mpr (of_decide_eq_true ht)).trans (d.eval hf).1

theorem Dual.upper (d : Dual) {r : IB} {t : IT} {x y z : ℝ} {v : Vec}
    (h : Candidate r t x y z v) (i j : Idx) :
    form d.M (triangle t i) (triangle t j) ≤ val (d.U r t)*form (G x y z) (triangle t i) (triangle t j) := by
  apply (div_le_iff₀ (h.posG i j)).mp
  rw [← d.polar]
  exact (Holds.gather (f:=fun i j => d.dotI (raw t i j)*invI (normI r t i j))
    (i:=i) (j:=j) (ratio_ok (d.eval (raw_ok t i j)) (h.normI t i j) (h.pos i j))).2

lemma Dual.vals (d : Dual) (o : Option Vec) (r : IB) (t : IT) :
    val ∘ d.g o.isSome r t = vals d.M o (val d.τ) (val (d.U r t)) := by
  ext i
  cases o <;> fin_cases i <;> rfl

lemma Dual.wall (d : Dual) {r : IB} {x y z : ℝ} (h : Within r x y z) (P : Vec → Prop) :
    IWall (Superlevel x y z P d.M (val d.τ)) (d.wallI r) :=
  ⟨_,Wall.dual _ _ _ _ _ _,by simp [G_symm,d.symm],d.fits.sub (h.gram.scale (hold_exact _))⟩

#print axioms Dual.metric_ok
#print axioms Dual.upper
end RA18.Sphere.Fixed
