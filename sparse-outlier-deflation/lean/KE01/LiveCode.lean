import KE01.ProbeOps
import KE01.Built

/-! Live histories carry the actual compressed and raw inverse algorithms. -/
noncomputable section
open Matrix Finset
namespace KE01.TracePower.Trial
open Power Switch Stack Recursive
variable {Ω : Type} [Fintype Ω] {n i j m l : ℕ} {D : Trial n}

structure Context (D : Trial n) (l : ℕ) : Prop where
  norm : Normalized D.A
  tol : D.θ = theta D.L
  scales : Scale n D.L l D.baseShift
  initial : (n:ℝ)^2 ≤ D.up D.J
  base : (2000000 * D.L)^2 ≤ D.B

theorem context_of_reached {A : Mat n} {k : ℕ} {κ ε : ℝ} (hk : 1 ≤ k) (hkn : k < n)
    (hA : IsUnit A.det) (h : Normalized A) (hκ : 1 ≤ κ)
    (htail : sv A k ≤ κ * sv A (n-1)) (hj : Reached A l)
    (he : 0 < ε) (he' : ε < 1/2) :
    Context (ofReached hk hkn hA h hκ htail hj he he' (by decide : 2 ≤ 2000000)) l := by
  let D := ofReached hk hkn hA h hκ htail hj he he' (by decide : 2 ≤ 2000000)
  have hs : 1 ≤ D.L := le_trans (by decide : 1 ≤ 10) D.hL
  have hn : 0 < n := by omega
  have hl : l ≤ D.L := by change l ≤ 10+l+Cubic.doublings n ε; omega
  have hb : scale n l ≤ D.baseShift := le_baseShift (scale_pos hn l) hκ
  refine ⟨h, rfl, ⟨hn, hs, hl, D.hn', hb⟩, ?_, ?_⟩
  · have htop : scale n l ≤ D.v D.T :=
      hb.trans (shift_min D.Bgt.le D.Rgt.le D.hu D.T)
    exact (Schedule.ascent_spec htop).2.1
  · exact (Schedule.base_spec (by decide : 2 ≤ 2000000) hs).2.1

theorem Context.level (c : Context D l) (i : ℕ) : Scale n D.L l (D.v i) :=
  c.scales.increase (shift_min D.Bgt.le D.Rgt.le D.hu i)

theorem Context.top (c : Context D l) (j : ℕ) : Scale n D.L l (D.up j) :=
  (c.level D.T).increase (le_mul_of_one_le_left (D.shift_pos D.T).le
    (one_le_pow₀ (by norm_num)))

theorem Context.limited (c : Context D l) (i : ℕ) : Limited (D.X i) := by
  intro a b
  have hx := c.norm.1 a b
  unfold X endpoint
  split_ifs <;> try exact hx
  rw [KE01.terminal, KE01.cross_apply]
  split <;> first | exact hx | norm_num

theorem masked (D : Trial n) (j : ℕ) (x : Vec n) :
    len2 ((D.A - D.X D.T) *ᵥ x) ≤ 2*D.up j*len2 x := by
  rw [D.top_matrix]
  have h₁ := (endpoint_structure (by exact lt_trans (by decide : 0 < 1) D.Rgt) D.cover).1 x
  exact h₁.trans (mul_le_mul_of_nonneg_right (by linarith [D.up_tail j]) (len2_nonneg x))

theorem Context.stage (c : Context D l) (i j : ℕ) : Scale n D.L l (D.shift i j) := by
  rw [shift]
  split
  · exact c.level i
  · exact c.top j

theorem shift_err (D : Trial n) (i j : ℕ) (hi : i ≤ D.T) (x : Vec n) :
    len2 ((D.A - D.X i) *ᵥ x) ≤ 2*D.shift i j*len2 x := by
  rcases hi.eq_or_lt with rfl | hi
  · simpa [shift] using D.masked j x
  · simp only [X, shift, ite_eq_left hi, sub_self, zero_mulVec, len2, zero_dotProduct]
    exact mul_nonneg (mul_nonneg (by norm_num) (D.shift_pos i).le) (len2_nonneg _)


abbrev Core (U : Layer Ω n) := ∀ w : Ω, Code (selected (U.col.z w))

structure Realized (D : Trial n) (p : Stage Ω n) (i j : ℕ) (f : Core p.U) : Prop where
  level : i ≤ D.T
  point : ∀ w, p.pass w → p.U.Point (D.X i) (D.shift i j) w
  rows : ∀ w, floorOK (p.U.row.r w)
  cols : ∀ w, floorOK (p.U.col.r w)
  core : ∀ w, p.pass w → Accurate (primal (p.U.core (D.X i) w) (D.shift i j))
      (f w).mat (theta D.L)
  valid : ∀ w, (f w).Valid

def raw (D : Trial n) (p : Stage Ω n) (i j : ℕ) (f : Core p.U) (w : Ω) : Code n :=
  descend D.A (p.U.row.short (D.X i) w) (p.U.core (D.X i) w)
    (D.shift i j) (D.shift i j) D.L (f w)

variable {p : Stage Ω n} {f : Core p.U}

theorem Realized.raw_valid (h : D.Realized p i j f) (c : Context D l) (w : Ω) :
    (D.raw p i j f w).Valid :=
  descend_valid _ _ _ (c.stage i j).positive le_rfl _ (h.valid w)

theorem Realized.raw_correct (h : D.Realized p i j f) (c : Context D l)
    (w : Ω) (hw : p.pass w) :
    Accurate (primal D.A (D.shift i j)) (D.raw p i j f w).mat (theta D.L) := by
  have hs := c.stage i j
  exact descend_accurate hs le_rfl
    (core_size (h.rows w) (h.cols w) _ _ (c.limited i))
    (row_size (h.rows w) _ (c.limited i)) (h.core w hw)
    (raw_match hs.positive (D.shift_err i j h.level) (h.point w hw).1 (h.point w hw).2)

/-- The input to the terminal two-stage experiment. The first inverse is
for the masked matrix, and the second is built from the fresh rows. -/
def endCode (D : Trial n) (j : ℕ) (q : Ω → Code n) : D.EndInput Ω :=
  let Y := D.X D.T
  let v := 4 * D.up j
  let Q := fun h => (improve (gram Y v) (q h) 1 D.L).mat
  let E := rowSample Y Q (D.endRoot j) 4 (tiny n) D.L (5*D.L)
  ⟨Q, fun z => (columnOp (E.tall Y z) v D.L
     (improve (gram Y v) (q z.1) 1 D.L)).mat⟩

theorem end_ready (c : Context D l) (b : Tape Ω) (j : ℕ) (q : Ω → Code n)
    (hq : ∀ w, b.pass w → Accurate (primal D.A (4 * D.up j)) (q w).mat (theta D.L)) :
    D.EndReady b j (D.endCode j q) := by
  let Y := D.X D.T
  let v := 4 * D.up j
  let K := fun w => improve (gram Y v) (q w) 1 D.L
  let E := rowSample Y (fun w => (K w).mat) (D.endRoot j) 4 (tiny n) D.L (5*D.L)
  have h₁ : D.up j ≤ v := by unfold v; linarith [D.up_pos j]
  have hs := (c.top j).increase h₁
  have hv := hs.positive
  have hy (w : Ω) (hw : b.pass w) : Accurate (primal Y v) (K w).mat (theta D.L) := by
    have hp := primal_pos D.A hv
    refine improve_accurate (G := gram Y v) (primal_pos _ hv) hp le_rfl hs.budget
      (high_relax hp hs.budget (hq w hw)) (pair_mask hv ?_)
    intro x
    exact (D.masked j x).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h₁ (by norm_num)) (len2_nonneg x))
  unfold EndReady
  rw [c.tol]
  refine ⟨hy,?_⟩
  intro w hw hw'
  have hrow : Approx Y (E.short Y w) (D.up j) := hw'
  have hpa : Approx Y (E.tall Y w) v := by
    intro x
    have he : Stack.ridge (E.tall Y w) v x = Stack.ridge (E.short Y w) v x := by
      rw [Stack.ridge, Stack.ridge, Saved.tall, Rates.sample_len]; rfl
    rw [he]
    exact hrow.increase h₁ x
  have hf : floorOK (E.r w) :=
    probe_floor _ _ _ (by norm_num : (1:ℝ) ≤ 4) hs.pos D.hn' _
  exact columnOp_correct hs (tall_size hf _ (c.limited D.T)) (hy w.1 hw) (pair_primal hv hpa)

/-- The row solve for interior probes uses the next shift. The column solve
uses the new and old row samples together. -/
def innerCode (D : Trial n) (p : Stage Ω n) (i : ℕ) (f : Core p.U) : D.InnerInput Ω :=
  let Y := D.X (i+1)
  let q := D.raw p (i+1) 0 f
  let Q := fun w => (q w).mat
  let E := rowSample D.A Q (D.innerRoot i) (D.γ i) (tiny n) D.L (5*D.L)
  ⟨Q, fun z => (columnOp (Stack.join (E.tall D.A z) (p.U.row.tall Y z.1))
      (D.v (i+1)) D.L (q z.1)).mat⟩


theorem inner_ready (c : Context D l) (hi : i < D.T) (h : D.Realized p (i+1) 0 f) :
    D.InnerReady p i (D.innerCode p i f) := by
  let Y := D.X (i+1)
  let q := D.raw p (i+1) 0 f
  let Q := fun w => (q w).mat
  let E := rowSample D.A Q (D.innerRoot i) (D.γ i) (tiny n) D.L (5*D.L)
  have hz := D.zero_shift (i+1) hi
  have hs := c.level (i+1)
  have hq (w : Ω) (hw : p.pass w) :
      Accurate (primal D.A (D.v (i+1))) (q w).mat (theta D.L) := by
    have ha := h.raw_correct c w hw
    rw [hz] at ha
    exact ha
  have hh : D.v i ≤ D.v (i+1) := shift_mono D.Bgt.le D.hu D.R (Nat.le_succ i)
  unfold InnerReady
  rw [c.tol, D.next hi]
  refine ⟨hq, ?_⟩
  intro w hw hrow
  have hx : Approx D.A (E.short D.A w) (D.v i) := hrow
  have hf : floorOK (E.r w) := probe_floor _ _ _ (D.ge_one i) hs.pos D.hn' _
  have he := (h.point w.1 hw).1
  rw [hz] at he
  have hmask := D.shift_err (i+1) 0 hi
  rw [hz] at hmask
  refine columnOp_correct hs (join_size (tall_size hf _ c.norm.1)
      (tall_size (h.rows w.1) _ (c.limited (i+1)))) (hq _ hw)
    (pair_stack hs.positive hmask ?_ ?_)
  · intro x
    simp only [Stack.ridge, Saved.tall, Rates.sample_len]
    exact hx.increase hh x
  · intro x
    simp only [Stack.ridge, Saved.tall, Rates.sample_len]
    exact he x


def endCore (D : Trial n) (b : Tape Ω) (j : ℕ) (z : D.EndInput Ω) :
    Core (D.terminal b j z).U :=
  fun w => Recursive.exact ((D.terminal b j z).U.core (D.X D.T) w) (D.up j)

theorem end_realized (D : Trial n) (b : Tape Ω) (j : ℕ) (z : D.EndInput Ω) :
    D.Realized (D.terminal b j z) D.T j (D.endCore b j z) := by
  have hn := (show 1 ≤ 2 by decide).trans D.dim
  have hv := D.up_pos j
  refine ⟨le_rfl, ?_, ?_, ?_, ?_, fun w => (exact_valid _ hv D.L).1⟩
  · intro w hw
    rw [shift, ite_eq_right (lt_irrefl _)]
    exact hw.2.1
  · intro w
    exact probe_floor _ _ _ (by norm_num : (1:ℝ) ≤ 4) hn D.hn' _
  · intro w
    exact probe_floor _ _ _ (by norm_num : (1:ℝ) ≤ 4) hn D.hn' _
  · intro w _
    rw [shift, ite_eq_right (lt_irrefl _)]
    exact (exact_valid _ hv D.L).2.1

def innerCore (D : Trial n) (p : Stage Ω n) (i : ℕ) (f : Core p.U) (z : D.InnerInput Ω) :
    Core (D.inner p i z).U :=
  let U := (D.inner p i z).U
  let V := earlier p.U D.L
  let Y := D.X (i+1)
  fun w => descend (U.core D.A w) (packedCore V.row U.col Y w) (V.core Y w)
    (D.v i) (D.v (i+1)) D.L (f w.1.1)


theorem inner_realized (c : Context D l) (hi : i < D.T) (h : D.Realized p (i+1) 0 f)
    (z : D.InnerInput Ω) :
    D.Realized (D.inner p i z) i 0 (D.innerCore p i f z) := by
  let U := (D.inner p i z).U
  let V := earlier p.U D.L
  let Y := D.X (i+1)
  have hn := (show 1 ≤ 2 by decide).trans D.dim
  have hh : D.v i ≤ D.v (i+1) := shift_mono D.Bgt.le D.hu D.R (Nat.le_succ i)
  have hf (w : Inside Ω D.L n) : floorOK (U.col.r w) :=
    probe_floor _ _ _ (D.ge_one i) hn D.hn' _
  refine ⟨hi.le, ?_, fun w => probe_floor _ _ _ (D.ge_one i) hn D.hn' _, hf, ?_, ?_⟩
  · intro w hw
    rw [X, ite_eq_left hi, shift, ite_eq_left hi]
    exact hw.2.1
  · intro w hw
    rw [X, ite_eq_left hi, shift, ite_eq_left hi]
    have he : Transfers U V D.A Y (D.v (i+1)) w := hw.2.2.1
    have hq := h.core w.1.1 hw.1
    rw [D.zero_shift (i+1) hi] at hq
    have hc : SizeBound (V.core Y w) n :=
      core_size (h.rows w.1.1) (h.cols w.1.1) _ _ (c.limited (i+1))
    have hu : SizeBound (packedCore V.row U.col Y w) n :=
      core_size (h.rows w.1.1) (hf w) _ _ (c.limited (i+1))
    exact descend_accurate (c.level i) hh hc hu hq
      ⟨shift_pair (D.shift_pos i) hh he.1, dual_pair (D.shift_pos _) he.2⟩
  · intro w
    exact descend_valid _ _ _ (D.shift_pos i) hh _ (h.valid _)

end KE01.TracePower.Trial
