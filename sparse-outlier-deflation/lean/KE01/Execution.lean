import KE01.LiveCode

/-! A finite random experiment, including all adaptive stages and their
actual inverse codes. The flag 'pass' is never used by this recursion. -/

noncomputable section
open Matrix Finset
namespace KE01.TracePower.Trial
open Power Switch Stack Recursive
variable {n i j l : ℕ} {D : Trial n}

structure Bank (n : ℕ) where
  Ω : Type
  inst : Fintype Ω
  p : @Stage Ω inst n
  f : letI := inst; Core p.U
  times : Ω → ℕ → ℕ
  clear : Ω → Prop

attribute [instance] Bank.inst

def startBank (D : Trial n) : Bank n :=
  let z := D.endCode D.J (fun _ : Unit => start D.A (4*D.up D.J) D.L)
  let g := D.endCore seed D.J z
  ⟨_, inferInstance, D.terminal seed D.J z, g, fun w _ => (g w).cost,
    fun w => True ∧ SizeOk (D.terminal seed D.J z).U w (finalCap D.k D.L)⟩

def addEnd (D : Trial n) (a : Bank n) (j : ℕ) : Bank n :=
  let z := D.endCode j (D.raw a.p D.T (j+1) a.f)
  let g := D.endCore a.p.toTape j z
  ⟨_, inferInstance, D.terminal a.p.toTape j z, g, fun w _ => (g w).cost,
    fun w => a.clear w.1.1 ∧ SizeOk (D.terminal a.p.toTape j z).U w (finalCap D.k D.L)⟩

def addInner (D : Trial n) (a : Bank n) (i : ℕ) : Bank n :=
  let z := D.innerCode a.p i a.f
  let g := D.innerCore a.p i a.f z
  ⟨_, inferInstance, D.inner a.p i z, g,
    fun w r => if r = i then (g w).cost else a.times w.1.1 r,
    fun w => a.clear w.1.1 ∧ edgeWork (D.inner a.p i z).U (earlier a.p.U D.L) D.A (D.X (i+1)) w ≤ D.cap i⟩

structure EdgeSuffix (D : Trial n) (i : ℕ) (w t : ℕ → ℕ) : Prop where
  step : ∀ r, i ≤ r → r < D.T → (t r:ℝ) + w r ≤
    D.B * Real.sqrt (D.ρ (r+1) / D.ρ r) * ((t (r+1):ℝ) + w (r+1) + w r)
  last : t D.T ≤ D.B * w D.T

structure Valid (D : Trial n) (a : Bank n) (i j : ℕ) : Prop where
  built : D.Built a.p i j
  realized : D.Realized a.p i j a.f
  clear : ∀ w, a.p.pass w → a.clear w
  fits : ∀ w, a.clear w → D.Suffix (a.p.slots w) i
  time : ∀ w, a.times w i = (a.f w).cost
  count : ∀ w, nnz (a.p.U.core (D.X i) w) ≤ a.p.slots w i
  suffix : ∀ w, D.EdgeSuffix i (a.p.slots w) (a.times w)

theorem end_valid (D : Trial n) {Ω : Type} [Fintype Ω] (b : Tape Ω) (j : ℕ)
    (z : D.EndInput Ω) (ok : Ω → Prop) (ho : ∀ w, b.pass w → ok w)
    (hb : D.Built (D.terminal b j z) D.T j) :
    D.Valid ⟨_, inferInstance, D.terminal b j z, D.endCore b j z,
      fun w _ => (D.endCore b j z w).cost,
      fun w => ok w.1.1 ∧ SizeOk (D.terminal b j z).U w (finalCap D.k D.L)⟩ D.T j := by
  refine ⟨hb, D.end_realized _ _ _, ?_, ?_, fun _ => rfl, ?_, ?_⟩
  · intro w hw
    exact ⟨ho _ hw.1, hw.2.2⟩
  · intro w hw
    exact ⟨fun r hr hr' => False.elim ((not_lt.mpr hr) hr'),terminal_slots _ hw.2⟩
  · intro w
    change nnz _ ≤ endSlots (D.terminal b j z).U (D.X D.T) w
    unfold endSlots
    exact le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)
  · intro w
    refine ⟨fun r h h' => False.elim ((not_lt.mpr h) h'), ?_⟩
    change 2 * selected ((D.terminal b j z).U.col.z w)^2 ≤
      D.B * endSlots (D.terminal b j z).U (D.X D.T) w
    exact Nat.mul_le_mul D.Bgt (Nat.le_add_left _ _)

theorem startBank_valid (c : Context D l) : D.Valid D.startBank D.T D.J := by
  apply D.end_valid _ _ _ (fun _ => True) (fun _ _ => trivial)
  apply Built.first
  apply end_ready c
  intro _ _
  have hp := D.up_pos D.J
  exact start_correct c.norm (by linarith) c.scales.budget (by linarith [c.initial])

variable {a : Bank n}

theorem addEnd_valid (c : Context D l) (h : D.Valid a D.T (j+1)) :
    D.Valid (D.addEnd a j) D.T j := by
  apply D.end_valid _ _ _ a.clear h.clear
  apply Built.descend h.built
  apply end_ready c
  intro w hw
  have hx := h.realized.raw_correct c w hw
  rw [show D.shift D.T (j+1) = 4*D.up j by
    simp only [shift, lt_self_iff_false, ↓reduceIte, up, pow_succ]; ring] at hx
  exact hx

theorem EdgeSuffix.extend {w t : ℕ → ℕ} {W H : ℕ}
    (h : D.EdgeSuffix (i+1) w t) (hi : i < D.T)
    (ha : (H:ℝ) + W ≤ D.B * Real.sqrt (D.ρ (i+1) / D.ρ i) * ((t (i+1):ℝ) + w (i+1) + W)) :
    D.EdgeSuffix i (fun r => if r = i then W else w r) (fun r => if r = i then H else t r) := by
  constructor
  · intro r hr hR
    rcases hr.eq_or_lt with rfl | hl
    · simpa using ha
    · simpa [hl.ne', show r+1 ≠ i by omega] using h.step r hl hR
  · simpa [hi.ne'] using h.last

theorem addInner_valid (c : Context D l) (hi : i < D.T) (h : D.Valid a (i+1) 0) :
    D.Valid (D.addInner a i) i 0 := by
  let z := D.innerCode a.p i a.f
  let U := (D.inner a.p i z).U
  let V := earlier a.p.U D.L
  let Y := D.X (i+1)
  refine ⟨Built.step hi h.built (inner_ready c hi h.realized),
    inner_realized c hi h.realized z, ?_, ?_, ?_, ?_, ?_⟩
  · intro w hw
    exact ⟨h.clear _ hw.1, hw.2.2.2⟩
  · intro w hw
    exact D.suffix_cons (h.fits _ hw.1) (edgeSlots U V D.A Y w)
      ((edgeSlots_cast U V D.A Y w).le.trans hw.2) hi
  · intro w
    exact ite_eq_left rfl
  · intro w
    change nnz (U.core (D.X i) w) ≤ if i = i then edgeSlots U V D.A Y w else _
    rw [X, ite_eq_left hi, ite_eq_left rfl]
    unfold edgeSlots
    exact le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)
  · intro w
    change Inside a.Ω D.L n at w
    refine (h.suffix w.1.1).extend (W := edgeSlots U V D.A Y w)
      (H := (D.innerCore a.p i a.f z w).cost) hi ?_
    rw [h.time w.1.1]
    have hd : footprint (U.core D.A w) (packedCore V.row U.col Y w) ≤
        edgeSlots U V D.A Y w := by unfold footprint edgeSlots; omega
    have he := descend_work (q := a.f w.1.1) hd (h.count w.1.1)
      (D.shift_pos i) (shift_mono D.Bgt.le D.hu D.R (Nat.le_succ i)) c.scales.budget c.base
    have eq : (D.baseShift * D.ρ (i+1)) / D.v i = D.ρ (i+1) / D.ρ i :=
      mul_div_mul_left _ _ D.hu.ne'
    rw [show Recursive.shift D.B D.R D.baseShift (i+1) / D.v i =
      D.ρ (i+1) / D.ρ i from eq] at he
    exact he

def ends (D : Trial n) : ℕ → Bank n
  | 0 => D.startBank
  | r+1 => D.addEnd (D.ends r) (D.J-(r+1))

theorem ends_valid (c : Context D l) (r : ℕ) (hr : r ≤ D.J) :
    D.Valid (D.ends r) D.T (D.J-r) := by
  induction r with
  | zero => exact startBank_valid c
  | succ r ih =>
    apply addEnd_valid c
    rw [show D.J-(r+1)+1 = D.J-r by omega]
    exact ih (by omega)

def down (D : Trial n) : ℕ → Bank n
  | 0 => D.ends D.J
  | r+1 => D.addInner (D.down r) (D.T-(r+1))

theorem down_valid (c : Context D l) (r : ℕ) (hr : r ≤ D.T) :
    D.Valid (D.down r) (D.T-r) 0 := by
  induction r with
  | zero => simpa [down] using ends_valid c D.J le_rfl
  | succ r ih =>
    apply addInner_valid c (by omega)
    rw [show D.T-(r+1)+1 = D.T-r by omega]
    exact ih (by omega)

def experiment (D : Trial n) := D.down D.T

theorem execute (c : Context D l) : D.Valid D.experiment 0 0 := by
  simpa [experiment] using down_valid c D.T le_rfl

theorem Valid.edges (h : D.Valid a 0 0) (w : a.Ω) :
    Schedule.Edges D.B D.R D.T (a.p.slots w) (a.times w) :=
  ⟨fun i hi => (h.suffix w).step i (Nat.zero_le _) hi, (h.suffix w).last⟩

end KE01.TracePower.Trial
