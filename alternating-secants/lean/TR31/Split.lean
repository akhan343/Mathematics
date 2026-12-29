module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic

/-! An integral-minor version of the codimension induction.
The two witnesses are allowed to prescribe conflicting entries on shared frames.
The product argument below is over the infinite integral domain ℤ. -/
@[expose] public section
namespace TR31.Split
open Matrix

/-- Natural coordinates start at zero. A cut function gives cumulative block sizes. -/
def InBlock (e : ℕ → ℕ) (t i : ℕ) := e (t-1) ≤ i ∧ i < e t
instance (e : ℕ → ℕ) (t i : ℕ) : Decidable (InBlock e t i) := by
  unfold InBlock
  infer_instance

structure Col (p : ℕ) where
  t : ℕ
  j : ℕ
  i : ℕ
  l : Fin p

variable {p n h k u v : ℕ} {e a b : ℕ → ℕ}
abbrev Row (p : ℕ) := Fin p → ℕ
abbrev Var (p : ℕ) := ℕ × ℕ × ℕ × Fin p
abbrev Frame (p : ℕ) (R : Type) := Var p → R

def RowOK (e : ℕ → ℕ) (h n : ℕ) (r : Row p) : Prop :=
  StrictMono r ∧ (∀ i, r i < n) ∧ ∀ t, 0 < t → t ≤ h → ∃ i, InBlock e t (r i)

def ColOK (e : ℕ → ℕ) (h n : ℕ) (a : ℕ → ℕ) (c : Col p) : Prop :=
  c.t ≤ h ∧ c.j < a c.t ∧ c.i < n ∧ (c.t ≠ 0 → InBlock e c.t c.i)

variable {R S : Type} [CommRing R] [CommRing S]

/-- A column of the affine derivative replaces one factor by a basis vector. -/
def entry (e : ℕ → ℕ) (x : Frame p R) (r : Row p) (c : Col p) : R :=
  (Matrix.of fun i l : Fin p =>
    if l = c.l then (if r i = c.i then (1:R) else 0)
    else if InBlock e c.t (r i) then 0 else x (c.t,c.j,r i,l)).det

def mat (e : ℕ → ℕ) (x : Frame p R) {ι κ : Type}
    (r : ι → Row p) (c : κ → Col p) : Matrix ι κ R :=
  .of fun i j => entry e x (r i) (c j)

/-- Nonzero integral minor. The row and column lists need not be proved
injective separately since a repeated index forces a zero determinant. -/
def W (p : ℕ) (e : ℕ → ℕ) (h n : ℕ) (a : ℕ → ℕ) (u : ℕ) : Prop :=
  ∃ (r : Fin u → Row p) (c : Fin u → Col p), (∀ i, RowOK e h n (r i)) ∧
    (∀ j, ColOK e h n a (c j)) ∧ ∃ x : Frame p ℤ, (mat e x r c).det ≠ 0

theorem map_minor (φ : R →+* S) (e : ℕ → ℕ) (x : Frame p R)
    (r : Fin u → Row p) (c : Fin u → Col p) :
    φ (mat e x r c).det = (mat e (φ ∘ x) r c).det := by
  rw [RingHom.map_det]
  congr 1
  ext i j
  change φ (entry e x (r i) (c j)) = _
  unfold entry
  rw [RingHom.map_det]
  change _ = (Matrix.of _).det
  congr 1
  ext l m
  simp only [RingHom.mapMatrix_apply, map_apply, of_apply, Function.comp_apply]
  split_ifs <;> simp

/-- Reduction modulo an arbitrary natural modulus suffices. -/
theorem of_mod {q : ℕ} [NeZero q] (r : Fin u → Row p) (c : Fin u → Col p)
    (hr : ∀ i, RowOK e h n (r i)) (hc : ∀ j, ColOK e h n a (c j))
    (x : Frame p (ZMod q)) (hx : (mat e x r c).det ≠ 0) : W p e h n a u := by
  let y : Frame p ℤ := fun j => (x j).val
  refine ⟨r,c,hr,hc,y,fun hy => hx ?_⟩
  have hxy : (Int.castRingHom (ZMod q)) ∘ y = x := by ext1 i; simp [y]
  have heq := map_minor (Int.castRingHom (ZMod q)) e y r c
  rwa [hxy, hy, map_zero, eq_comm] at heq

theorem W.extend (hw : W p e h n a u) {n' : ℕ} {a' : ℕ → ℕ} (hn : n ≤ n')
    (ha : ∀ t, t ≤ h → a t ≤ a' t) : W p e h n' a' u := by
  obtain ⟨r,c,hr,hc,hx⟩ := hw
  exact ⟨r,c,fun i => ⟨(hr i).1, fun j => lt_of_lt_of_le ((hr i).2.1 j) hn, (hr i).2.2⟩,
    fun j => ⟨(hc j).1, lt_of_lt_of_le (hc j).2.1 (ha _ (hc j).1),
      lt_of_lt_of_le (hc j).2.2.1 hn, (hc j).2.2.2⟩, hx⟩

/-- Insert a block of length k after d coordinates. -/
def shift (d k i : ℕ) := if i < d then i else i+k

lemma shift_strict (d k : ℕ) : StrictMono (shift d k) := by
  intro i j hij
  unfold shift
  split_ifs <;> omega

def liftCol (d k : ℕ) (c : Col p) : Col p := {c with i := shift d k c.i}

def otherCol (h : ℕ) (a : ℕ → ℕ) (c : Col p) : Col p :=
  if c.t = h+1 then {c with t := 0} else {c with j := c.j + a c.t}

def smaller (e : ℕ → ℕ) (h k : ℕ) (x : Frame p R) : Frame p R :=
  fun (t,j,i,l) => x (t,j,shift (e h) k i,l)

def residual (h : ℕ) (a : ℕ → ℕ) (x : Frame p R) : Frame p R :=
  fun (t,j,i,l) => if t = h+1 then x (0,j,i,l) else x (t,j+a t,i,l)

/-- Specialize the trace points to miss the new block. -/
def spec (e : ℕ → ℕ) (h : ℕ) (a : ℕ → ℕ) (x : Frame p R) : Frame p R :=
  fun (t,j,i,l) => if j < a t ∧ InBlock e (h+1) i then 0 else x (t,j,i,l)

lemma simultaneous (e : ℕ → ℕ) (h k : ℕ) (a : ℕ → ℕ)
    (r : Fin u → Row p) (c : Fin u → Col p) (s : Fin v → Row p) (d : Fin v → Col p)
    (hd : ∀ j, (d j).t = h+1 → (d j).j < a 0)
    (x y : Frame p ℤ) (hx : (mat e x r c).det ≠ 0) (hy : (mat e y s d).det ≠ 0) :
    ∃ z : Frame p ℤ, (mat e (smaller e h k z) r c).det ≠ 0 ∧
      (mat e (residual h a z) s d).det ≠ 0 := by
  let X : Frame p (MvPolynomial (Var p) ℤ) := MvPolynomial.X
  let f := (mat e (smaller e h k X) r c).det
  let g := (mat e (residual h a X) s d).det
  have hf (w : Frame p ℤ) : MvPolynomial.eval w f = (mat e (smaller e h k w) r c).det := by
    unfold f
    rw [map_minor]
    congr 2
    funext ⟨t,j,i,l⟩
    simp [smaller,X]
  have hg (w : Frame p ℤ) : MvPolynomial.eval w g = (mat e (residual h a w) s d).det := by
    unfold g
    rw [map_minor]
    congr 2
    funext ⟨t,j,i,l⟩
    by_cases ht : t = h + 1 <;> simp [residual,X,ht]
  have fne : f ≠ 0 := by
    let w : Frame p ℤ := fun (t,j,i,l) => x (t,j,if i < e h then i else i-k,l)
    have hrew : smaller e h k w = x := by
      funext ⟨t,j,i,l⟩
      simp only [smaller,w,shift]
      by_cases ht : i < e h
      · simp [ht]
      · simp [ht, show ¬i+k < e h by omega]
    intro hz
    apply hx
    simpa [hz,hrew] using (hf w).symm
  have gne : g ≠ 0 := by
    let w : Frame p ℤ := fun (t,j,i,l) =>
      if t = 0 ∧ j < a 0 then y (h+1,j,i,l) else y (t,j-a t,i,l)
    -- The residual only reads the new tag on indices below a 0.
    have hrew (j : Fin v) (hc : (d j).t = h+1 → (d j).j < a 0) :
        ∀ i l, residual h a w ((d j).t,(d j).j,i,l) =
          y ((d j).t,(d j).j,i,l) := by
      intro i l
      by_cases he : (d j).t = h+1
      · simp [residual,w,hc he,he]
      · have hn : ¬((d j).t = 0 ∧ (d j).j + a (d j).t < a 0) := by
          rintro ⟨ht,hl⟩
          rw [ht] at hl
          omega
        simp [residual,w,he,hn]
    intro hz
    apply hy
    have heq := hg w
    rw [hz,map_zero] at heq
    rw [← show mat e (residual h a w) s d = mat e y s d by
      ext i j
      simp [mat,entry,hrew j (by exact hd j)]]
    exact heq.symm
  by_contra! hbad
  apply mul_ne_zero fne gne
  apply MvPolynomial.funext
  intro w
  rw [map_mul, hf, hg, map_zero, mul_eq_zero]
  exact or_iff_not_imp_left.mpr (hbad w)

section Insert
variable (he : Monotone e) (he0 : e 0 = 0) (hk : e (h+1) = e h + k)

include he in
lemma oldBlock {t i : ℕ} (ht : t ≤ h) :
    InBlock e t (shift (e h) k i) ↔ InBlock e t i := by
  have := he ht
  unfold InBlock shift
  split <;> omega

include hk in
lemma misses (i : ℕ) : ¬ InBlock e (h+1) (shift (e h) k i) := by
  simp only [InBlock,Nat.add_sub_cancel,shift,hk]
  split <;> omega

include he in
lemma liftRow {r : Row p} (hr : RowOK e h n r) :
    RowOK e h (n+k) (shift (e h) k ∘ r) := by
  refine ⟨(shift_strict _ _).comp hr.1,?_,?_⟩
  · intro i
    have := hr.2.1 i
    simp only [Function.comp_apply,shift]
    split <;> omega
  · intro t ht hu
    obtain ⟨i,hi⟩ := hr.2.2 t ht hu
    exact ⟨i,(oldBlock he hu).mpr hi⟩

include he in
lemma liftOK {c : Col p} (hc : ColOK e h n a c) :
    ColOK e h (n+k) (fun t => a t + b t) (liftCol (e h) k c) := by
  refine ⟨hc.1,lt_of_lt_of_le hc.2.1 (Nat.le_add_right ..),?_,
    fun hne => (oldBlock he hc.1).mpr (hc.2.2.2 hne)⟩
  have := hc.2.2.1
  simp only [liftCol,shift]
  split <;> omega

lemma otherOK {d : Col p} (hd : ColOK e (h+1) n b d) (hb : b (h+1) = a 0) :
    ColOK e h n (fun t => a t + b t) (otherCol h a d) := by
  obtain ⟨ht,hj,hi,hb'⟩ := hd
  by_cases hh : d.t = h+1
  · rw [hh,hb] at hj
    simp [ColOK,otherCol,hh,hi,lt_of_lt_of_le hj (Nat.le_add_right (a 0) (b 0))]
  · simp only [ColOK,otherCol,ite_eq_right hh]
    exact ⟨by omega,by omega,hi,hb'⟩

include he hk in
lemma trace_entry (x : Frame p ℤ) {c : Col p} (hc : ColOK e h n a c) (r : Row p) :
    entry e (spec e h a x) (shift (e h) k ∘ r) (liftCol (e h) k c) =
      entry e (smaller e h k x) r c := by
  unfold entry
  congr 1
  ext i l
  simp only [of_apply,liftCol,Function.comp_apply, (shift_strict (e h) k).injective.eq_iff,
    oldBlock he hc.1, spec, misses hk, and_false, ite_false, smaller]

include hk in
lemma zero_entry (x : Frame p ℤ) {c : Col p} (hc : ColOK e h n a c)
    {s : Row p} (hs : RowOK e (h+1) (n+k) s) :
    entry e (spec e h a x) s (liftCol (e h) k c) = 0 := by
  obtain ⟨i,hi⟩ := hs.2.2 (h+1) (by omega) le_rfl
  have hne : s i ≠ shift (e h) k c.i := by
    intro heq
    exact misses hk c.i (heq ▸ hi)
  apply det_eq_zero_of_row_eq_zero i
  intro l
  simp [liftCol,spec,hi,hne,hc.2.1]

include he0 in
lemma residual_entry (x : Frame p ℤ) {d : Col p} (hd : ColOK e (h+1) n b d)
    (hb : b (h+1) = a 0) (s : Row p) :
    entry e (spec e h a x) s (otherCol h a d) =
      entry e (residual h a x) s d := by
  unfold entry
  congr 1
  ext i l
  by_cases hh : d.t = h+1
  · have hj := hd.2.1
    rw [hh,hb] at hj
    have hem : ¬ InBlock e 0 (s i) := by simp [InBlock,he0]
    simp [otherCol,hh,spec,hj,residual,hem]
  · have hj : ¬d.j + a d.t < a d.t := by omega
    simp [otherCol,hh,spec,hj,residual]

/- Glue trace and residual, identifying the new tag with exactly the trace's free points.
No inequality on counts beyond these equalities is needed. -/
include he he0 hk in
theorem glue (hb : b (h+1) = a 0) (A : W p e h n a u)
    (B : W p e (h+1) (n+k) b v) :
    W p e h (n+k) (fun t => a t + b t) (u+v) := by
  obtain ⟨r,c,hr,hc,x,hx⟩ := A
  obtain ⟨s,d,hs,hd,y,hy⟩ := B
  have hbound (j : Fin v) (hj : (d j).t = h+1) : (d j).j < a 0 := by
    rw [← hb, ← hj]
    exact (hd j).2.1
  obtain ⟨z,hz,hz'⟩ := simultaneous e h k a r c s d hbound x y hx hy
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
    | inr j => exact otherOK (hd j) hb
  · have hmat : mat e (spec e h a z) rr cc =
        fromBlocks (mat e (smaller e h k z) r c) (mat e (spec e h a z) f g')
          0 (mat e (residual h a z) s d) := by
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
end TR31.Split
