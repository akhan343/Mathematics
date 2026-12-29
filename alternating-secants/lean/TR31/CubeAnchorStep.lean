module

public import TR31.CubeAnchorCore

/-!
# Inserting a block in a mixed cubic witness

An ordinary step retains all four kinds of frames. Each free trace
frame gains the new tag in the residual. The two witnesses need not
make the same choices for the entries of a shared frame.
-/

@[expose] public section
namespace TR31.CubeAnchor
open Matrix
open Split (InBlock Row RowOK shift shift_strict oldBlock misses liftRow)

variable {n h k u v : ℕ} {e : ℕ → ℕ} {a b : Counts}

def liftCol (d k : ℕ) (c : Col) : Col := {c with i := shift d k c.i}

def otherCol (h : ℕ) (a : Counts) (c : Col) : Col :=
  if c.t = h+1 then {c with t := 0} else {c with j := c.j + a c.t c.q}

def smaller (e : ℕ → ℕ) (h k : ℕ) : Var → Var :=
  fun (t,q,j,i,l) => (t,q,j,shift (e h) k i,l)

def residual (h : ℕ) (a : Counts) : Var → Var :=
  fun (t,q,j,i,l) => if t = h+1 then (0,q,j,i,l) else (t,q,j+a t q,i,l)

/-- Force trace frames to miss the new coordinate block. -/
def spec (e : ℕ → ℕ) (h : ℕ) (a : Counts) (x : Frame ℤ) : Frame ℤ :=
  fun (t,q,j,i,l) => if j < a t q ∧ InBlock e (h+1) i then 0 else x (t,q,j,i,l)

lemma smaller_recovers (e : ℕ → ℕ) (h k : ℕ) (c : Fin u → Col) :
    Recovers (smaller e h k) c := by
  refine ⟨fun (t,q,j,i,l) => (t,q,j,if i < e h then i else i-k,l),?_⟩
  intro j i l
  by_cases ht : i < e h
  · simp [smaller,shift,ht]
  · simp [smaller,shift,ht,show ¬i+k < e h by omega]

lemma residual_recovers (h : ℕ) (a : Counts) (d : Fin v → Col)
    (hd : ∀ j, (d j).t = h+1 → (d j).j < a 0 (d j).q) :
    Recovers (residual h a) d := by
  refine ⟨fun (t,q,j,i,l) =>
    if t = 0 ∧ j < a 0 q then (h+1,q,j,i,l) else (t,q,j-a t q,i,l),?_⟩
  intro j i l
  by_cases he : (d j).t = h+1
  · simp [residual,hd j he,he]
  · have hn : ¬((d j).t = 0 ∧ (d j).j + a (d j).t (d j).q < a 0 (d j).q) := by
      rintro ⟨ht,hl⟩
      rw [ht] at hl
      omega
    simp [residual,he,hn]

section Insert

variable (he : Monotone e) (he0 : e 0 = 0) (hk : e (h+1) = e h + k)

include he in
lemma liftOK {c : Col} (hc : ColOK e h n a c) :
    ColOK e h (n+k) (fun t q => a t q + b t q) (liftCol (e h) k c) := by
  obtain ⟨ht,hj,hi,hblock,hpartial,hcarrier⟩ := hc
  refine ⟨ht,lt_of_lt_of_le hj (Nat.le_add_right ..),?_,
    fun hne => (oldBlock he ht).mpr (hblock hne),hpartial,?_⟩
  · simp only [liftCol,shift]
    split <;> omega
  · intro hq
    obtain ⟨hh,hne,hl⟩ := hcarrier hq
    exact ⟨hh,hne,fun h3 => ⟨(hl h3).1,(oldBlock he hh).mpr (hl h3).2⟩⟩

lemma otherOK {d : Col} (hd : ColOK e (h+1) n b d)
    (hcarrier : ∀ t, t ≤ h → ∀ q : Fin 4, 2 ≤ q.val → q.val-1 = h+1 → b t q = 0) (hb : ∀ q, b (h+1) q = a 0 q) :
    ColOK e h n (fun t q => a t q + b t q) (otherCol h a d) := by
  obtain ⟨ht,hj,hi,hblock,hpartial,hq⟩ := hd
  by_cases hh : d.t = h+1
  · rw [hh,hb] at hj
    simp only [ColOK,otherCol,ite_eq_left hh]
    refine ⟨Nat.zero_le _,lt_of_lt_of_le hj (Nat.le_add_right ..),hi,by simp,hpartial,?_⟩
    intro heq
    obtain ⟨_,hne,hl⟩ := hq heq
    exact ⟨by have := hq heq; omega,by omega,fun h3 => False.elim (by have := (hl h3).1; omega)⟩
  · simp only [ColOK,otherCol,ite_eq_right hh]
    refine ⟨by omega,by omega,hi,hblock,hpartial,?_⟩
    intro heq
    refine ⟨?_,(hq heq).2⟩
    by_contra! hzero
    have := (hq heq).1
    have hz := hcarrier d.t (by omega) d.q heq (by omega)
    omega

include he hk in
lemma trace_entry (x : Frame ℤ) {c : Col} (hc : ColOK e h n a c) (r : Row 3) :
    entry e (spec e h a x) (shift (e h) k ∘ r) (liftCol (e h) k c) =
      entry e (x ∘ smaller e h k) r c := by
  unfold entry
  congr 1
  ext i l
  simp only [of_apply,liftCol,Function.comp_apply,(shift_strict (e h) k).injective.eq_iff,
    oldBlock he hc.1,spec,misses hk,and_false,ite_false,smaller]
  by_cases hq : 2 ≤ c.q.val
  · simp only [oldBlock he (hc.2.2.2.2.2 hq).1]
  · simp [hq]

include hk in
lemma zero_entry (x : Frame ℤ) {c : Col} (hc : ColOK e h n a c)
    {s : Row 3} (hs : RowOK e (h+1) (n+k) s) :
    entry e (spec e h a x) s (liftCol (e h) k c) = 0 := by
  obtain ⟨i,hi⟩ := hs.2.2 (h+1) (by omega) le_rfl
  have hne : s i ≠ shift (e h) k c.i := by
    intro heq
    exact misses hk c.i (heq ▸ hi)
  apply det_eq_zero_of_row_eq_zero i
  intro l
  simp [liftCol,spec,hi,hne,hc.2.1]

include he0 in
lemma residual_entry (x : Frame ℤ) {d : Col} (hd : ColOK e (h+1) n b d)
    (hb : ∀ q, b (h+1) q = a 0 q) (s : Row 3) :
    entry e (spec e h a x) s (otherCol h a d) =
      entry e (x ∘ residual h a) s d := by
  unfold entry
  congr 1
  ext i l
  by_cases hh : d.t = h+1
  · have hj := hd.2.1
    rw [hh,hb] at hj
    have hem : ¬ InBlock e 0 (s i) := by simp [InBlock,he0]
    by_cases hsi : InBlock e (h+1) (s i) <;>
      simp [otherCol,hh,spec,hj,residual,hem,hsi]
  · have hj : ¬d.j + a d.t d.q < a d.t d.q := by omega
    simp [otherCol,hh,spec,hj,residual]

include he he0 hk in
/-- Ordinary mixed gluing. No residual frame with an old tag or free
index may have its carrier condition on the new block. -/
theorem glue (hcarrier : ∀ t, t ≤ h → ∀ q : Fin 4, 2 ≤ q.val → q.val-1 = h+1 → b t q = 0) (hb : ∀ q, b (h+1) q = a 0 q)
    (A : W e h n a u) (B : W e (h+1) (n+k) b v) :
    W e h (n+k) (fun t q => a t q + b t q) (u+v) := by
  obtain ⟨r,c,hr,hc,x,hx⟩ := A
  obtain ⟨s,d,hs,hd,y,hy⟩ := B
  have hbound (j : Fin v) (hj : (d j).t = h+1) : (d j).j < a 0 (d j).q := by
    rw [← hb, ← hj]
    exact (hd j).2.1
  obtain ⟨z,hz,hz'⟩ := simultaneous _ _ e r c s d (smaller_recovers e h k c)
    (residual_recovers h a d hbound) x y hx hy
  let f := fun i => shift (e h) k ∘ r i
  let g := fun j => liftCol (e h) k (c j)
  let g' := fun j => otherCol h a (d j)
  let rr := Sum.elim f s
  let cc := Sum.elim g g'
  let E : Fin (u+v) ≃ Fin u ⊕ Fin v := finSumFinEquiv.symm
  refine ⟨rr ∘ E, cc ∘ E, ?_, ?_, spec e h a z, ?_⟩
  · intro i
    simp only [Function.comp_apply]
    cases E i with
    | inl i => exact liftRow he (hr i)
    | inr i => exact ⟨(hs i).1,(hs i).2.1,fun t ht ht' => (hs i).2.2 t ht (by omega)⟩
  · intro j
    simp only [Function.comp_apply]
    cases E j with
    | inl j => exact liftOK he (hc j)
    | inr j => exact otherOK (hd j) hcarrier hb
  · have hmat : mat e (spec e h a z) rr cc =
        fromBlocks (mat e (z ∘ smaller e h k) r c) (mat e (spec e h a z) f g')
          0 (mat e (z ∘ residual h a) s d) := by
      ext i j
      cases i with
      | inl i =>
        cases j with
        | inl j => exact trace_entry he hk z (hc j) (r i)
        | inr j => rfl
      | inr i =>
        cases j with
        | inl j => exact zero_entry hk z (hc j) (hs i)
        | inr j => exact residual_entry he0 z (hd j) hb (s i)
    change ((mat e (spec e h a z) rr cc).submatrix E E).det ≠ 0
    rw [det_submatrix_equiv_self,hmat,det_fromBlocks_zero₂₁]
    exact mul_ne_zero hz hz'

end Insert
end TR31.CubeAnchor
