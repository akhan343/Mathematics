import KE01.Early

/-! A second unmasked chain. The first row/column pair at the target
terminal shift uses the last inverse of the initialization chain. -/
noncomputable section
open Matrix Finset
open scoped Classical
namespace KE01.TracePower.Early
open Power Switch Stack Recursive
variable {n i : ℕ} {u v g b a δ M : ℝ}

structure State (n : ℕ) where
  Ω : Type
  inst : Fintype Ω
  law : letI := inst; History Ω
  U : Layer Ω n
  f : ∀ w, Code (selected (U.col.z w))
  clear : Ω → Prop
  ops : Ω → ℕ

attribute [instance] State.inst

namespace Params
variable {p : Params n} {e : State n}

def raw (p : Params n) (e : State n) (v : ℝ) (w : e.Ω) : Code n :=
  descend p.A (e.U.row.short p.A w) (e.U.core p.A w) v v p.L (e.f w)

structure Safe (p : Params n) (e : State n) : Prop where
  full : totalMass e.law = 1
  row : ∀ w, floorOK (e.U.row.r w)
  col : ∀ w, floorOK (e.U.col.r w)
  valid : ∀ w, (e.f w).Valid

structure Good (p : Params n) (e : State n) (v b : ℝ) (r : ℕ) : Prop extends p.Safe e where
  live : ∃ q : History e.Ω, Dominated q e.law ∧ 1 - r*allowance p.L ≤ totalMass q ∧
    e.U.Valid q p.A v b (Trial.tiny n) p.L ∧ ∀ w, 0 < q.mass w →
      e.clear w ∧ Accurate (primal (e.U.core p.A w) v) (e.f w).mat (theta p.L)

variable {r : ℕ}

theorem Safe.raw_valid (h : p.Safe e) (hv : 0 < v) (w : e.Ω) :
    (p.raw e v w).Valid :=
  descend_valid _ _ _ hv le_rfl _ (h.valid _)

theorem raw_good (h : p.Safe e) (hs : Scale n p.L p.l v) (q : History e.Ω)
    (hU : e.U.Valid q p.A v b (Trial.tiny n) p.L)
    (w : e.Ω) (hw : 0 < q.mass w)
    (ha : Accurate (primal (e.U.core p.A w) v) (e.f w).mat (theta p.L)) :
    Accurate (primal p.A v) (p.raw e v w).mat (theta p.L) := by
  refine descend_accurate hs le_rfl (core_size (h.row w) (h.col w) _ _ p.d.norm.1)
    (row_size (h.row w) _ p.d.norm.1) ha
    (raw_match hs.positive ?_ (hU.rows.approx _ hw) (hU.dual _ hw))
  intro x
  rw [sub_self,zero_mulVec,len2,zero_dotProduct]
  exact mul_nonneg (mul_nonneg (by norm_num) hs.positive.le) (len2_nonneg x)

def warm (p : Params n) : State n :=
  let D := p.D
  let a := D.experiment
  ⟨a.Ω, a.inst, a.p.law, a.p.U, a.f, a.clear, D.downCharge D.T⟩

theorem warm_good (p : Params n) :
    p.Good p.warm (p.v p.T) (p.D.γ 0) (p.D.losses 0 0) := by
  let D := p.D
  have h := Trial.execute p.context
  have hc := (D.certified h.built).2
  have hx : D.X 0 = p.A := ite_eq_left D.Tpos
  have hv : D.shift 0 0 = p.v p.T := by
    rw [D.zero_shift 0 (Nat.zero_le _),← p.terminal]
    simp [Trial.v,Trial.ρ,Schedule.rhoN,min_eq_left D.Rgt.le]
    rfl
  refine ⟨⟨hc.full,h.realized.rows,h.realized.cols,h.realized.valid⟩,?_⟩
  obtain ⟨q,hq,hm,hU,hgood⟩ := hc.live
  rw [hx,hv] at hU
  refine ⟨q,hq,hm,hU,?_⟩
  intro w hw
  have hf := h.realized.core w (hgood w hw)
  rw [hx,hv] at hf
  exact ⟨h.clear _ (hgood w hw),hf⟩


/-- One shared-column experiment at two shifts u ≤ v. -/
structure Edge (p : Params n) where
  u : ℝ
  v : ℝ
  g : ℝ
  b : ℝ
  cap : ℝ
  scale : Scale n p.L p.l u
  ratio : 1 ≤ g
  prev : 1 ≤ b
  next : g*u = v
  pos : 0 < cap
  bound : edgeMean n (nnz p.A) p.k p.L (sv p.A p.k ^ 2) u g b (Trial.tiny n) ≤ allowance p.L*cap

def initial (p : Params n) : Edge p :=
  ⟨p.v p.T,p.v p.T,1,p.D.γ 0,p.topCap,p.scale_ok _,le_rfl,p.D.ge_one _,one_mul _,
    insideCap_pos p.d.hk p.hL (by exact_mod_cast p.Bgt.le)
      (by exact_mod_cast (show 0 < p.R from Nat.zero_lt_of_lt p.Rgt)),
    p.top⟩

def edge (p : Params n) (i : ℕ) : Edge p :=
  ⟨p.v i,p.v (i+1),p.γ i,p.γ (i+1),p.cap i,p.scale_ok _,p.ge_one _,p.ge_one _,p.next _,
    insideCap_pos p.d.hk p.hL (by exact_mod_cast p.Bgt.le) (p.ρpos _),p.recurrence _⟩

namespace Edge
variable (s : Edge p) (e : State n)
theorem le : s.u ≤ s.v := s.next ▸ le_mul_of_one_le_left s.scale.positive.le s.ratio
theorem high : Scale n p.L p.l s.v := s.scale.increase s.le

def Q (w : e.Ω) := (p.raw e s.v w).mat
def E := rowSample p.A (s.Q e) (Real.sqrt s.v) s.g (Trial.tiny n) p.L (5*p.L)
def S (w : e.Ω × RowOutcome p.L n) :=
  Stack.join ((s.E e).tall p.A w) (e.U.row.tall p.A w.1)
def P (w : e.Ω × RowOutcome p.L n) :=
  (columnOp (s.S e w) s.v p.L (p.raw e s.v w.1)).mat

def U := interiorLayer p.A p.A e.U (s.Q e) p.L (5*p.L) (s.P e)
  (Real.sqrt s.v) s.g (Trial.tiny n)
def law := interiorLaw e.law p.A p.A e.U (s.Q e) p.L (5*p.L) (s.P e)
  (Real.sqrt s.v) s.g (Trial.tiny n)

def clear (w : Inside e.Ω p.L n) :=
  e.clear w.1.1 ∧ edgeWork (s.U e) (earlier e.U p.L) p.A p.A w ≤ s.cap

def ops (w : Inside e.Ω p.L n) :=
  e.ops w.1.1 + if e.clear w.1.1 then Trial.setup (nnz p.A) n p.L +
    Trial.probeOps p.A (s.S e w.1) (p.raw e s.v w.1.1) s.v (Real.sqrt s.v) w.1.2.1 w.2.1 else 0

def core (w : Inside e.Ω p.L n) :=
  descend ((s.U e).core p.A w) (packedCore (earlier e.U p.L).row (s.U e).col p.A w)
    (e.U.core p.A w.1.1) s.u s.v p.L (e.f w.1.1)

def draw : State n :=
  ⟨_,inferInstance,s.law e,s.U e,s.core e,s.clear e,s.ops e⟩

variable {e}

theorem safe (h : p.Safe e) : p.Safe (s.draw e) := by
  refine ⟨?_,?_,?_,?_⟩
  · exact (interior_total e.law p.A p.A e.U (s.Q e) p.L (5*p.L) (s.P e)
      (Real.sqrt s.v) s.g (Trial.tiny n)).trans h.full
  · intro w
    exact probe_floor _ _ _ s.ratio p.positive p.dim _
  · intro w
    exact probe_floor _ _ _ s.ratio p.positive p.dim _
  · intro w
    exact descend_valid _ _ _ s.scale.positive s.le p.L (h.valid _)

set_option maxHeartbeats 600000 in
theorem good (h : p.Good e s.v s.b r) : p.Good (s.draw e) s.u s.g (r+5) := by
  refine ⟨s.safe h.toSafe,?_⟩
  obtain ⟨q,hq,hm,hU,hgood⟩ := h.live
  have hq' (w : e.Ω) (hw : 0 < q.mass w) :
      Accuracy p.A (s.Q e w) (s.g*s.u) (theta p.L) := by
    rw [s.next]
    exact raw_good h.toSafe s.high q hU w hw (hgood w hw).2
  have hp (w : e.Ω × RowOutcome p.L n) (hw : 0 < q.mass w.1)
      (hr : Approx p.A ((s.E e).short p.A w) s.u) :
      Accuracy (s.S e w)ᵀ (s.P e w) (s.g*s.u) (theta p.L) := by
    rw [s.next]
    have hf : floorOK ((s.E e).r w) := probe_floor _ _ _ s.ratio p.positive p.dim _
    have ha := raw_good h.toSafe s.high q hU _ hw (hgood _ hw).2
    refine columnOp_correct s.high (join_size (tall_size hf _ p.d.norm.1)
      (tall_size (h.row w.1) _ p.d.norm.1)) ha (pair_stack (Z:=p.A) s.high.positive ?_ ?_ ?_)
    · intro x
      rw [sub_self,zero_mulVec,len2,zero_dotProduct]
      exact mul_nonneg (mul_nonneg (by norm_num) s.high.positive.le) (len2_nonneg _)
    · intro x
      simp only [Stack.ridge, Saved.tall, Rates.sample_len]
      exact hr.increase s.le x
    · intro x
      simp only [Stack.ridge, Saved.tall, Rates.sample_len]
      exact hU.rows.approx _ hw x
  have hV : e.U.Valid q p.A (s.g*s.u) s.b (Trial.tiny n) p.L := by rw [s.next]; exact hU
  have hθ : theta p.L = p.D.θ := p.context.tol.symm
  obtain ⟨q',hdom,hb,hU',_,hpoint⟩ := interior_step (lt_trans (by decide : 0 < 1) p.D.Rgt)
    p.D.cover (Or.inl (rfl : p.A = p.A)) q e.U hV (s.Q e) (s.P e) s.scale.positive
    s.ratio s.prev ((Real.sq_sqrt s.high.positive.le).trans s.next.symm)
    (show 0 < theta p.L by rw [hθ]; exact p.D.ht) hq' hp
    (by rw [hθ]; exact p.D.hs) p.hL p.D.hn p.D.floor_spec.1 p.D.floor_spec.2 s.pos s.bound
  refine ⟨q',hdom.trans (Trial.interiorLaw_mono hq p.A p.A e.U (s.Q e) p.L (5*p.L)
    (s.P e) (Real.sqrt s.v) s.g (Trial.tiny n)), ?_,hU',?_⟩
  · exact p.D.add_loss (s:=5) hm (by rw [Nat.cast_ofNat]; exact hb)
  intro w hw
  obtain ⟨hw0,ht,hsize⟩ := hpoint w hw
  have h0 := hgood _ hw0
  refine ⟨⟨h0.1,hsize⟩,?_⟩
  rw [s.next] at ht
  have hc : SizeBound (e.U.core p.A w.1.1) n :=
    core_size (h.row _) (h.col _) _ _ p.d.norm.1
  have hu : SizeBound (packedCore (earlier e.U p.L).row (s.U e).col p.A w) n :=
    core_size (h.row w.1.1) ((s.safe h.toSafe).col w) _ _ p.d.norm.1
  exact descend_accurate s.scale s.le hc hu h0.2
    ⟨shift_pair s.scale.positive s.le ht.1,dual_pair s.high.positive ht.2⟩

end Edge
end Params
end KE01.TracePower.Early
