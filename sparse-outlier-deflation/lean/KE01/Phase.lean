import KE01.Charges
import KE01.ProbeCost
import KE01.LiveWork

/-! Uniform field charges for the actual terminal and interior draws,
including rejected draws. -/
noncomputable section
open Matrix Finset
open scoped Classical
namespace KE01.TracePower.Trial
open Power Switch Stack Recursive
variable {Ω : Type} [Fintype Ω] {n i j r l m : ℕ} {D : Trial n}
  {κ η Y : ℝ} {p : Bank n}

structure Plan (D : Trial n) (l : ℕ) (κ η Y : ℝ) : Prop extends Context D l where
  size : D.B = Schedule.base 2000000 D.L
  lower : 1 ≤ κ
  pos : 0 < η
  fits : Schedule.Fits (nnz D.A) D.k κ η Y

def H (D : Trial n) (η Y : ℝ) :=
  (Schedule.coefficient 2000000 (ChainCost.delta η) + 1) *
    (D.L:ℝ)^Schedule.logPower (ChainCost.delta η) * Y

def reserve (D : Trial n) (η Y : ℝ) :=
  10^13 * (D.L:ℝ)^3 * (D.B:ℝ)^3 * D.H η Y + 15 * ((Schedule.capScale D.L:ℝ) * D.k)^3

variable (c : Plan D l κ η Y)
include c

theorem Plan.sparse : (nnz D.A:ℝ)*κ ≤ D.H η Y := by
  have hf := c.fits.sparse c.lower
  have hn : 0 ≤ κ := zero_le_one.trans c.lower
  have hl : (1:ℝ) ≤ D.L := by exact_mod_cast c.scales.budget
  exact hf.trans (le_mul_of_one_le_left ((mul_nonneg (by positivity) hn).trans hf)
    (one_le_mul_of_one_le_of_one_le
      (le_add_of_nonneg_left (Schedule.coefficient_nonneg _ _)) (one_le_pow₀ hl)))

theorem Plan.entries : (nnz D.A:ℝ) ≤ D.H η Y :=
  (le_mul_of_one_le_right (by positivity) c.lower).trans c.sparse

theorem Plan.nonneg : 0 ≤ D.reserve η Y := by
  have h : 0 ≤ D.H η Y := (Nat.cast_nonneg _).trans c.entries
  unfold reserve
  positivity

theorem Plan.unscaled (h : D.Valid p i j) (w : p.Ω) (hw : p.clear w) :
    ((D.raw p.p i j p.f w).cost:ℝ) ≤ 100*D.B*D.H η Y := by
  have hr := h.raw_work c.toContext c.size w hw c.lower c.pos c.fits
  have hn : 0 ≤ D.H η Y := (Nat.cast_nonneg _).trans c.entries
  exact (le_mul_of_one_le_left (by positivity) c.lower).trans
    (hr.trans (mul_le_mul_of_nonneg_right (by gcongr; norm_num) hn))

omit c in
theorem setup_bound (D : Trial n) :
    setup (nnz D.A) n D.L ≤ 200000*D.L^2*nnz D.A := by
  have hl : 1 ≤ D.L := (by decide : 1 ≤ 10).trans D.hL
  have hn := D.hN
  have ht := Nat.le_self_pow (by decide : 2 ≠ 0) D.L
  have h1 := Nat.mul_le_mul_left D.L hn
  have h2 := Nat.mul_le_mul_right (nnz D.A) ht
  have h3 := Nat.le_mul_of_pos_left (nnz D.A) hl
  unfold setup
  nlinarith

theorem Plan.pair (X : Mat n) (S : Rect m n) (q : Code n) (v a : ℝ)
    (z : Schedule.Signs D.L n n) (y : Schedule.Signs D.L n m)
    (hx : nnz X ≤ nnz D.A) (hm : m ≤ 2*n) (hs : nnz S ≤ 2*nnz D.A)
    (hv : 0 < v) (hq : q.Valid)
    (hu : (q.cost:ℝ) ≤ 10100*(D.B:ℝ)^2*D.H η Y) :
    ((setup (nnz D.A) n D.L + probeOps X S q v a z y : ℕ):ℝ) ≤
      10^13*(D.L:ℝ)^3*(D.B:ℝ)^3*D.H η Y := by
  have hn : 1 ≤ n := (by decide : 1 ≤ 2).trans D.dim
  have hp := Schedule.probe_pair_cost X S q v a z y hn D.hN hx hm hs c.scales.budget c.base hv hq
  have hb : (1:ℝ) ≤ D.B := by exact_mod_cast D.Bgt.le
  have hl : (1:ℝ) ≤ D.L := by exact_mod_cast c.scales.budget
  have hh : 0 ≤ D.H η Y := (Nat.cast_nonneg _).trans c.entries
  have hh' : D.H η Y ≤ (D.B:ℝ)^2*D.H η Y := le_mul_of_one_le_left hh (one_le_pow₀ hb)
  have ht := Nat.cast_le (α := ℝ) |>.mpr (Nat.add_le_add D.setup_bound hp)
  push_cast at ht
  rw [Nat.cast_add]
  refine ht.trans ?_
  have hq' : (q.cost:ℝ) + nnz D.A ≤ 10101 * (D.B:ℝ)^2 * D.H η Y := by
    linarith only [hu,hh',c.entries]
  calc
    _ ≤ 200000*(D.L:ℝ)^3*((D.B:ℝ)^3*D.H η Y) +
        10^8*(D.L:ℝ)^3*D.B*(10101*(D.B:ℝ)^2*D.H η Y) := by
        have ha := c.entries.trans (le_mul_of_one_le_left hh (one_le_pow₀ hb (n:=3)))
        have hd : (D.L:ℝ) ≤ (D.L:ℝ)^3 := by simpa using pow_le_pow_right₀ hl (by decide : 1 ≤ 3)
        gcongr <;> norm_num
    _ = 1010100200000*(D.L:ℝ)^3*(D.B:ℝ)^3*D.H η Y := by ring
    _ ≤ _ := by gcongr; norm_num

set_option maxHeartbeats 600000 in
theorem Plan.endCharge (b : Tape Ω) (j : ℕ) (q : Ω → Code n) (w : Ends Ω D.L n)
    (hq : (q w.1.1).Valid) (hh : ((q w.1.1).cost:ℝ) ≤ 100*D.B*D.H η Y) :
    (D.endCharge b j q w:ℝ) ≤ D.reserve η Y := by
  let X := D.X D.T
  let v := 4*D.up j
  let r := fun h => improve (gram X v) (q h) 1 D.L
  let E := rowSample X (fun h => (r h).mat) (D.endRoot j) 4 (tiny n) D.L (5*D.L)
  have hn : 1 ≤ n := (by decide : 1 ≤ 2).trans D.dim
  have hb : (1:ℝ) ≤ D.B := by exact_mod_cast D.Bgt.le
  have hH : 0 ≤ D.H η Y := (Nat.cast_nonneg _).trans c.entries
  have hr : ((r w.1.1).cost:ℝ) ≤ 10100*(D.B:ℝ)^2*D.H η Y := by
    have hc := Nat.cast_le (α := ℝ) |>.mpr (Schedule.improve_cost X (q w.1.1) v hn D.hN
      (D.X_nnz _) c.scales.budget c.base)
    push_cast at hc
    refine hc.trans ?_
    have hx := c.entries.trans (le_mul_of_one_le_left hH hb)
    rw [show 10100*(D.B:ℝ)^2*D.H η Y = 100*D.B*(101*D.B*D.H η Y) by ring]
    exact mul_le_mul_of_nonneg_left (by linarith only [hh,hx]) (by positivity)
  have hs := D.tall_nnz D.T E w.1
  have hv : 0 < v := mul_pos (by norm_num) (D.up_pos _)
  have hp := c.pair X (E.tall X w.1) (r w.1.1) v (D.endRoot j) w.1.2.1 w.2.1
    (D.X_nnz _) (by omega) (hs.trans (by omega)) hv (improve_valid le_rfl (gram_valid _ _) hq _) hr
  rw [Trial.endCharge, Nat.cast_add, reserve]
  refine add_le_add hp ?_
  have he := Nat.cast_le (α:=ℝ) |>.mpr
    (D.coreCharge_bound (D.terminal b j (D.endCode j q)).U j w)
  push_cast at he
  exact he

theorem Plan.first (w : D.startBank.Ω) :
    (D.firstCharge w:ℝ) ≤ D.reserve η Y := by
  have hn : 1 ≤ n := (by decide : 1 ≤ 2).trans D.dim
  apply c.endCharge seed D.J _ _ (start_valid _ _ _)
  have h := Nat.cast_le (α:=ℝ) |>.mpr (Schedule.start_cost D.A (4*D.up D.J)
    hn D.hN le_rfl c.scales.budget c.base)
  push_cast at h
  exact h.trans (mul_le_mul_of_nonneg_left c.entries (by positivity))

theorem Plan.inner (h : D.Valid p (i+1) 0)
    (w : Inside p.Ω D.L n) (hw : p.clear w.1.1) :
    (D.innerCharge p i w:ℝ) ≤ D.reserve η Y := by
  let q := D.raw p.p (i+1) 0 p.f
  let E := rowSample D.A (fun u => (q u).mat) (D.innerRoot i) (D.γ i) (tiny n) D.L (5*D.L)
  let S := Stack.join (E.tall D.A w.1) (p.p.U.row.tall (D.X (i+1)) w.1.1)
  have hb : (1:ℝ) ≤ D.B := by exact_mod_cast D.Bgt.le
  have hs : nnz S ≤ 2*nnz D.A := by
    unfold S
    rw [Schedule.join_nnz,two_mul]
    exact Nat.add_le_add (E.tall_nnz _ _) (D.tall_nnz _ _ _)
  have hr : ((q w.1.1).cost:ℝ) ≤ 10100*(D.B:ℝ)^2*D.H η Y := by
    have hH : 0 ≤ D.H η Y := (Nat.cast_nonneg _).trans c.entries
    refine (c.unscaled h _ hw).trans ?_
    have hB : (D.B:ℝ) ≤ (D.B:ℝ)^2 := by nlinarith
    gcongr; norm_num
  exact (c.pair D.A S (q w.1.1) (D.v (i+1)) (D.innerRoot i) w.1.2.1 w.2.1
    le_rfl (by omega) hs (D.shift_pos _) (h.realized.raw_valid c.toContext _) hr).trans
    (le_add_of_nonneg_right (by positivity))

theorem Plan.ends (r : ℕ) (hr : r ≤ D.J) (w : (D.ends r).Ω) :
    (D.endsCharge r w : ℝ) ≤ ((r:ℝ)+1)*D.reserve η Y := by
  induction r with
  | zero => rw [endsCharge, Nat.cast_zero,zero_add,one_mul]; exact c.first w
  | succ r ih =>
    let a := D.ends r
    let j := D.J-(r+1)
    have h : D.Valid a D.T (j+1) := by
      rw [show j+1 = D.J-r by unfold j; omega]
      exact ends_valid c.toContext r (by omega)
    let z : Ends a.Ω D.L n := w
    rw [endsCharge]
    dsimp only [addEndCharge]
    rw [Nat.cast_add,Nat.cast_succ,add_mul ((r:ℝ)+1),one_mul]
    refine add_le_add (ih (by omega) z.1.1) ?_
    split
    next hw =>
      exact c.endCharge a.p.toTape j (D.raw a.p D.T (j+1) a.f) z
        (h.realized.raw_valid c.toContext _) (c.unscaled h _ hw)
    next => simpa only [Nat.cast_zero] using c.nonneg

theorem Plan.down (r : ℕ) (hr : r ≤ D.T) (w : (D.down r).Ω) :
    (D.downCharge r w : ℝ) ≤ ((D.J:ℝ)+1+r)*D.reserve η Y := by
  induction r with
  | zero => rw [downCharge,Nat.cast_zero,add_zero]; exact c.ends D.J le_rfl w
  | succ r ih =>
    let a := D.down r
    let i := D.T-(r+1)
    have h : D.Valid a (i+1) 0 := by
      rw [show i+1 = D.T-r by unfold i; omega]
      exact down_valid c.toContext r (by omega)
    let z : Inside a.Ω D.L n := w
    rw [downCharge]
    dsimp only [addInnerCharge]
    rw [Nat.cast_add,Nat.cast_succ,← add_assoc,add_mul,one_mul]
    refine add_le_add (ih (by omega) z.1.1) ?_
    split
    next hw => exact c.inner h z hw
    next => simpa only [Nat.cast_zero] using c.nonneg

theorem Plan.output (h : D.Valid p 0 0) (w : p.Ω) (hw : p.clear w)
    (s ε : ℝ) (b : Vec n) (z : Trials D.L n) :
    ((Schedule.checkedOutput D.A (D.raw p.p 0 0 p.f w) s κ ε b z).ops:ℝ) ≤ D.reserve η Y := by
  have hv := h.realized.raw_valid c.toContext w
  have hp := Nat.cast_le (α:=ℝ) |>.mpr (Schedule.output_spec D.A hv s κ ε b z).2
  have hn : 0 ≤ D.H η Y := (Nat.cast_nonneg _).trans c.entries
  have hb : (1:ℝ) ≤ D.B := by exact_mod_cast D.Bgt.le
  have hs : (nnz D.A:ℝ)*κ ≤ D.B * D.H η Y := c.sparse.trans (le_mul_of_one_le_left hn hb)
  refine hp.trans ((Schedule.output_charge hv b s ((by decide : 1 ≤ 2).trans D.dim)
    D.hN c.scales.budget c.lower hs ?_).trans ?_)
  · rw [← mul_assoc]
    exact h.raw_work c.toContext c.size w hw c.lower c.pos c.fits
  · rw [reserve]
    refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    rw [← mul_assoc]
    have hB : (D.B:ℝ) ≤ (D.B:ℝ)^3 := by simpa using pow_le_pow_right₀ hb (by decide : 1 ≤ 3)
    gcongr; norm_num

end KE01.TracePower.Trial
