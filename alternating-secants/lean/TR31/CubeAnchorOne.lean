module

public import TR31.CubeAnchorConcrete
public import TR31.AnchorONE

/-!
# Exact cubic interpolation at dimensions 1 modulo 9

In each tagged group of the two-cut trace, trade one full frame for
three partial frames. Cyclically permuting the three slots leaves each
determinant unchanged. The one-cut base has order 120.
-/

@[expose] public section
namespace TR31.CubeAnchor.One

def full (t : ℕ) := 9 * t.choose 2 + 4*t

lemma full_step (t : ℕ) : full (t+1) = full t + (9*t+4) := by
  unfold full
  rw [Nat.choose_succ_succ' t 1,Nat.choose_one_right]
  ring

def one (t : ℕ) : Counts :=
  fun i => if i = 0 then pair (9*t+4) 4 else pair (full t) (4*t)

def two (m : ℕ) : Counts :=
  fun i => if i = 0 then pair 9 0 else pair (m+3) 4

def transfer (m : ℕ) (c : Col) : Col :=
  if c.t ≠ 0 ∧ c.q = 0 ∧ c.j = m+3 then
    ⟨c.t,1,c.l.val+1,c.i,2⟩
  else c

def replace (m : ℕ) (x : Frame ℤ) : Frame ℤ :=
  fun (t,q,j,i,l) =>
    if t ≠ 0 ∧ q = 1 ∧ j ≠ 0 then
      x (t,0,m+3,i,⟨(j+l.val)%3, Nat.mod_lt _ (by decide)⟩)
    else x (t,q,j,i,l)

private lemma cols_bound {m : ℕ} {c : Col}
    (h : ColOK cuts 2 (m+18) (twoCounts m false) c) :
    (c.q = 0 ∨ c.q = 1) ∧ (c.q = 1 → c.j = 0) ∧
      (c.t ≠ 0 → c.q = 0 → c.j < m+4) := by
  have hl := h.2.1
  by_cases ht : c.t = 0 <;> simp [twoCounts,ht,pair] at hl <;> split_ifs at hl <;> omega

lemma transfer_ok {m : ℕ} {c : Col}
    (h : ColOK cuts 2 (m+18) (twoCounts m false) c) :
    ColOK cuts 2 (m+18) (two m) (transfer m c) := by
  obtain ⟨ht,hq,hi,he,hs,hc⟩ := h
  unfold transfer
  split
  · next hh =>
      refine ⟨ht,?_,hi,he,fun _ => rfl,?_⟩
      · simp [two,hh.1,pair]; omega
      · simp
  · next hh =>
      refine ⟨ht,?_,hi,he,hs,hc⟩
      by_cases h0 : c.t = 0 <;> simp [twoCounts,two,h0,pair] at hq ⊢ <;>
        split_ifs at hq ⊢ <;> omega

lemma replace_entry {m : ℕ} {c : Col}
    (hc : ColOK cuts 2 (m+18) (twoCounts m false) c)
    (x : Frame ℤ) (r : Split.Row 3) :
    entry cuts (replace m x) r (transfer m c) = entry cuts x r c := by
  unfold transfer
  split
  · next h =>
      obtain ⟨ht,hq,hj⟩ := h
      have he : c.l = 0 ∨ c.l = 1 ∨ c.l = 2 := by omega
      rcases he with he|he|he <;>
        simp [entry,Matrix.det_fin_three,replace,ht,hq,hj,he] <;> ring
  · have hj := (cols_bound hc).2.1
    unfold entry
    congr 1
    ext i l
    have hn : ¬(c.t ≠ 0 ∧ c.q = 1 ∧ c.j ≠ 0) := by aesop
    simp [replace,hn]

/-- Give one full tag in each group three separate last-slot frames. -/
theorem transfer_two (m : ℕ) :
    W cuts 2 (m+18) (two m) (81*(m+8)) := by
  obtain ⟨r,c,hr,hc,x,hx⟩ := all_two verified m false
  refine ⟨r,fun j => transfer m (c j),hr,fun j => transfer_ok (hc j),replace m x,?_⟩
  suffices mat cuts (replace m x) r (fun j => transfer m (c j)) = mat cuts x r c by rwa [this]
  ext i j
  exact replace_entry (hc j) x (r i)

def oneTest (t : ℕ) :=
  W cuts 1 (9*t+1+9) (one t) (delta (9*t+1))

def zeroTest (t : ℕ) :=
  W cuts 0 (9*t+1) (traceCounts (full t) (4*t)) ((9*t+1).choose 3)

def keys : ℕ := 0x30100020100010100000100030000020000010000000000
def starts : ℕ := 0x400

lemma one_zero : oneTest 0 := by
  have ho : WordOK ONE.witness keys starts cuts 1 10 8 120 (one 0) := by
    simp only [WordOK,ColOK]
    decide +kernel
  exact of_raw ONE.witness keys starts cuts 1 10 8 120 (one 0) ONE.rows ho ONE.raw_det

theorem all_one (t : ℕ) : oneTest t := by
  induction t with
  | zero => exact one_zero
  | succ t ih =>
    have g := glue (a := one t) (b := two (9*t+1))
      (h := 1) (k := 9) (n := 9*t+1+9) cuts_mono rfl rfl
      (by
        intro i hi q hq hh
        have eq : q = 3 := by omega
        interval_cases i <;> simp [two,eq,pair])
      (by intro q; simp [two,one,pair]) ih (transfer_two (9*t+1))
    unfold oneTest
    rw [show 9*(t+1)+1=9*t+1+9 by ring,delta_step]
    apply g.extend le_rfl
    intro j hj q
    interval_cases j <;> simp [one,two,pair,full_step] <;> split_ifs <;> omega

theorem all_zero (t : ℕ) : zeroTest t := by
  induction t with
  | zero =>
    change W cuts 0 1 (traceCounts 0 0) 0
    refine ⟨Fin.elim0,Fin.elim0,fun j => Fin.elim0 j,fun j => Fin.elim0 j,0,?_⟩
    simp
  | succ t ih =>
    have g := glue (a := traceCounts (full t) (4*t)) (b := one t)
      (h := 0) (k := 9) (n := 9*t+1) cuts_mono rfl rfl
      (by intros; unfold one; split_ifs <;> simp [pair] <;> split_ifs <;> omega)
      (fun _ => rfl) ih (all_one t)
    unfold zeroTest
    rw [show 9*(t+1)+1=9*t+1+9 by ring,rows_step]
    apply g.extend le_rfl
    intro j hj q
    interval_cases j
    simp [traceCounts,one,pair,full_step]
    split_ifs <;> omega

theorem anchor (e : ℕ → ℕ) (t : ℕ) :
    W e 0 (9*t+1) (traceCounts (full t) (4*t)) ((9*t+1).choose 3) := by
  obtain ⟨r,c,hr,hc,x,hx⟩ := all_zero t
  have ht (j) : (c j).t = 0 := Nat.eq_zero_of_le_zero (hc j).1
  have hq (j) : ¬2 ≤ (c j).q.val := fun h => by have := (hc j).2.2.2.2.2 h; omega
  refine ⟨r,c,fun i => ⟨(hr i).1,(hr i).2.1,by intros; omega⟩,
    fun j => ⟨(hc j).1,(hc j).2.1,(hc j).2.2.1,by simp [ht j],
      (hc j).2.2.2.2.1, fun h => False.elim (hq j h)⟩,x,?_⟩
  suffices mat e x r c = mat cuts x r c by rwa [this]
  ext i j
  have hem (e : ℕ → ℕ) (i : ℕ) : ¬Split.InBlock e 0 i := by simp [Split.InBlock]
  simp [mat,entry,ht j,hq j,hem]

#print axioms transfer_two
#print axioms anchor

end TR31.CubeAnchor.One
