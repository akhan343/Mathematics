import KE01.Randomized
import KE01.ScheduleSetup
import KE01.SelectorBits

/-! Charges on the actual adaptive histories. A full draw specifies the
unused suffix too. It is charged only up to the first failed size test.
Setup is an explicit slot model for sparse assembly and scalar control.
The paper describes its implementation. -/
noncomputable section
open Matrix Finset
open scoped Classical
namespace KE01.TracePower.Trial
open Power Switch Stack Recursive
variable {Ω : Type} [Fintype Ω] {n i j r l m : ℕ} {D : Trial n}

/-- Per stage reserve two groups of augmented sign probes, selector
bits, separate multiplication and comparisons per rounding step,
three sparse reweightings, and preprocessing/threshold arithmetic.
These are charged even if the stage rejects. -/
def setup (N n L : ℕ) :=
  256*(100*L+1)*(5*n) + 2*n*(2*(5*L)) + 2*n*(6+3*(5*L)) +
    3*N + 1000*L^2*N

def probeOps (X : Mat n) (S : Rect m n) (q : Code n) (v a : ℝ)
    {L : ℕ} (rows : Schedule.Signs L n n) (cols : Schedule.Signs L n m) :=
  (Schedule.estimates X q a rows).ops +
    (Schedule.estimates Sᵀ (Schedule.columnCode S v q L) a cols).ops

def terminalProbes (D : Trial n) (j : ℕ) (q : Ω → Code n) (w : Ends Ω D.L n) :=
  let X := D.X D.T
  let v := 4*D.up j
  let r := fun h => improve (gram X v) (q h) 1 D.L
  let E := rowSample X (fun h => (r h).mat) (D.endRoot j) 4 (tiny n) D.L (5*D.L)
  probeOps X (E.tall X w.1) (r w.1.1) v (D.endRoot j) w.1.2.1 w.2.1

def coreCharge (D : Trial n) (U : Layer Ω n) (j : ℕ) (w : Ω) :=
  if SizeOk U w (finalCap D.k D.L) then
    (Schedule.construct (U.core (D.X D.T) w) (D.up j)).ops
  else 0

def endCharge (D : Trial n) (b : Tape Ω) (j : ℕ) (q : Ω → Code n) (w : Ends Ω D.L n) :=
  setup (nnz D.A) n D.L + D.terminalProbes j q w +
    D.coreCharge (D.terminal b j (D.endCode j q)).U j w

def innerCharge (D : Trial n) (p : Bank n) (i : ℕ) (w : Inside p.Ω D.L n) :=
  let q := D.raw p.p (i+1) 0 p.f
  let E := rowSample D.A (fun u => (q u).mat) (D.innerRoot i) (D.γ i) (tiny n) D.L (5*D.L)
  let S := Stack.join (E.tall D.A w.1) (p.p.U.row.tall (D.X (i+1)) w.1.1)
  setup (nnz D.A) n D.L + probeOps D.A S (q w.1.1) (D.v (i+1)) (D.innerRoot i) w.1.2.1 w.2.1

def firstCharge (D : Trial n) (w : D.startBank.Ω) :=
  D.endCharge seed D.J (fun _ : Unit => start D.A (4*D.up D.J) D.L) w

def addEndCharge (D : Trial n) (p : Bank n) (j : ℕ) (f : p.Ω → ℕ)
    (w : (D.addEnd p j).Ω) :=
  let z : Ends p.Ω D.L n := w
  f z.1.1 + if p.clear z.1.1 then D.endCharge p.p.toTape j (D.raw p.p D.T (j+1) p.f) z else 0

def addInnerCharge (D : Trial n) (p : Bank n) (i : ℕ) (f : p.Ω → ℕ)
    (w : (D.addInner p i).Ω) :=
  let z : Inside p.Ω D.L n := w
  f z.1.1 + if p.clear z.1.1 then D.innerCharge p i z else 0

def endsCharge (D : Trial n) : (r : ℕ) → (D.ends r).Ω → ℕ
  | 0 => D.firstCharge
  | r+1 => D.addEndCharge (D.ends r) (D.J-(r+1)) (D.endsCharge r)

def downCharge (D : Trial n) : (r : ℕ) → (D.down r).Ω → ℕ
  | 0 => D.endsCharge D.J
  | r+1 => D.addInnerCharge (D.down r) (D.T-(r+1)) (D.downCharge r)

omit [Fintype Ω] in
theorem coreCharge_bound (D : Trial n) (U : Layer Ω n) (j : ℕ) (w : Ω) :
    D.coreCharge U j w ≤ 15*(Schedule.capScale D.L * D.k)^3 := by
  rw [coreCharge]
  split
  next h =>
    obtain ⟨hr,hc⟩ := h
    unfold finalCap at hr hc
    exact Schedule.construct_cost _ (D.up_pos j)
      (by unfold Schedule.capScale; exact_mod_cast hr)
      (by unfold Schedule.capScale; exact_mod_cast hc)
  next => omega

theorem core_match (D : Trial n) (b : Tape Ω) (j : ℕ) (z : D.EndInput Ω)
    (w : Ends Ω D.L n) :
    let U := (D.terminal b j z).U
    let c := Schedule.construct (U.core (D.X D.T) w) (D.up j)
    c.val = D.endCore b j z w ∧
      (SizeOk U w (finalCap D.k D.L) → D.coreCharge U j w = c.ops) := by
  intro U c
  exact ⟨(Schedule.construct_spec _ (D.up_pos j)).1, fun h => ite_eq_left h⟩

end KE01.TracePower.Trial
