module
public import TR31.CubeAnchor

/-!
# Pairing a first-tag partial with a second-block carrier

The first r partials tagged on block one acquire two additional variation
slots from the r second-block carriers with that same tag. This recovers
r full tagged frames. Remaining partial frames retain their kind.
-/

@[expose] public section
namespace TR31.CubeAnchor
open Matrix
open Split (InBlock Row RowOK shift shift_strict oldBlock misses liftRow)

variable {n k u v : ℕ} {e : ℕ → ℕ} {a b : Counts}

def tagJoin (a b : Counts) : Counts :=
  fun t q =>
    if t = 1 then
      if q = 0 then a 1 0 + b 1 3 + b 1 0
      else if q = 1 then a 1 1 - b 1 3 + b 1 1 else 0
    else a t q + b t q

namespace Tag

def lift (e : ℕ → ℕ) (k : ℕ) (a b : Counts) (c : Col) : Col :=
  let y := liftCol (e 1) k c
  if c.t = 1 ∧ c.q = 1 then
    if c.j < b 1 3 then {y with q := 0, j := a 1 0+c.j}
    else {y with j := c.j-b 1 3}
  else y

def other (a b : Counts) (d : Col) : Col :=
  if d.t = 1 then
    if d.q = 3 then {d with q := 0, j := a 1 0+d.j}
    else if d.q = 0 then {d with j := a 1 0+b 1 3+d.j}
    else {d with j := a 1 1-b 1 3+d.j}
  else otherCol 1 a d

def res (a : Counts) : Var → Var :=
  fun (t,q,j,i,l) => if t = 1 ∧ q = 3 then (1,1,j,i,l)
    else residual 1 a (t,q,j,i,l)

def specialize (e : ℕ → ℕ) (a b : Counts) (x : Frame ℤ) : Frame ℤ :=
  fun (t,q,j,i,l) =>
    if t = 1 then
      if q = 0 then
        if j < a 1 0 then if InBlock e 2 i then 0 else x (1,0,j,i,l)
        else if j < a 1 0+b 1 3 then
          if InBlock e 2 i ∧ l ≠ 2 then 0 else x (1,1,j-a 1 0,i,l)
        else x (1,0,j-b 1 3,i,l)
      else if j+b 1 3 < a 1 1 ∧ InBlock e 2 i then 0 else x (1,1,j+b 1 3,i,l)
    else spec e 1 a x (t,q,j,i,l)

lemma trace_kind {c : Col} (hc : ColOK e 1 n a c) (ht : c.t = 1) :
    c.q = 0 ∨ c.q = 1 := by
  by_contra! h
  obtain ⟨_,_,_⟩ := hc.2.2.2.2.2 (by omega)
  omega

lemma other_kind {c : Col} (hc : ColOK e 2 n a c) (ht : c.t = 1) :
    c.q = 0 ∨ c.q = 1 ∨ c.q = 3 := by
  by_contra! h
  obtain ⟨_,_,_⟩ := hc.2.2.2.2.2 (by omega)
  omega

lemma recover (d : Fin v → Col) (hd : ∀ j, ColOK e 2 n b (d j))
    (hb : ∀ q, b 2 q = a 0 q) (hl : b 1 3 ≤ a 1 1) : Recovers (res a) d := by
  refine ⟨fun (t,q,j,i,l) =>
    if t = 1 ∧ q = 1 ∧ j < a 1 1 then (1,3,j,i,l)
    else if t = 0 ∧ j < a 0 q then (2,q,j,i,l)
    else (t,q,j-a t q,i,l),?_⟩
  intro j i l
  have hj := (hd j).2.1
  by_cases ht : (d j).t = 1
  · rw [ht] at hj
    rcases other_kind (hd j) ht with hq|hq|hq <;> rw [hq] at hj <;>
      simp [res,residual,ht,hq]
    omega
  by_cases hv : (d j).t = 2
  · rw [hv,hb] at hj
    simp [res,residual,hv,hj]
  have h0 : (d j).t = 0 := by have := (hd j).1; omega
  simp [res,residual,h0]

lemma lift_ok (he : Monotone e) {c : Col} (hc : ColOK e 1 n a c) :
    ColOK e 1 (n+k) (tagJoin a b) (lift e k a b c) := by
  have h := liftOK (k := k) (b := b) he hc
  by_cases ht : c.t = 1
  · have hi := h.2.2.1
    have hb := h.2.2.2.1 (by simp [liftCol,ht])
    have hj := hc.2.1
    simp only [liftCol,ht] at hi hb hj
    rcases trace_kind hc ht with hq|hq
    · rw [hq] at hj
      simp [ColOK,lift,liftCol,ht,hq,tagJoin,hi,hb]
      omega
    · rw [hq] at hj
      have hs := hc.2.2.2.2.1 hq
      by_cases hz : c.j < b 1 3 <;>
        simp [ColOK,lift,liftCol,ht,hq,tagJoin,hi,hb,hz,hs] <;> omega
  · simpa [lift,ht,ColOK,liftCol,tagJoin] using h

lemma other_ok {d : Col} (hd : ColOK e 2 n b d)
    (hb : ∀ q, b 2 q = a 0 q) (hz : b 0 3 = 0) :
    ColOK e 1 n (tagJoin a b) (other a b d) := by
  by_cases ht : d.t = 1
  · have hbl := hd.2.2.2.1 (by omega)
    have hi := hd.2.2.1
    have hj := hd.2.1
    rw [ht] at hj hbl
    rcases other_kind hd ht with hq|hq|hq
    · rw [hq] at hj
      simp [ColOK,other,ht,hq,tagJoin,hi,hbl,hj]
    · rw [hq] at hj
      simp [ColOK,other,ht,hq,tagJoin,hi,hbl,hj,hd.2.2.2.2.1 hq]
    · rw [hq] at hj
      simp [ColOK,other,ht,hq,tagJoin,hi,hbl]
      omega
  · let b' : Counts := fun t q => if t=1 then 0 else b t q
    have hd' : ColOK e (1+1) n b' d := by simpa [ColOK,b',ht] using hd
    have h := otherOK (a := a) hd' (by
      intro t h q hh hv
      have hq : q=3 := by omega
      interval_cases t <;> simp [b',hq,hz]) (fun q => hb q)
    by_cases hh : d.t=2 <;>
      simpa [ColOK,b',ht,hh,other,otherCol,tagJoin] using h

lemma outside (x : Frame ℤ) {c : Col} (ht : c.t ≠ 1) (r : Row 3) :
    entry e (specialize e a b x) r c = entry e (spec e 1 a x) r c := by
  simp [entry,specialize,ht]

lemma left_entry (he : Monotone e) (hk : e 2 = e 1+k)
    (x : Frame ℤ) {c : Col} (hc : ColOK e 1 n a c) (r : Row 3) :
    entry e (specialize e a b x) (shift (e 1) k ∘ r) (lift e k a b c) =
      entry e (x ∘ smaller e 1 k) r c := by
  by_cases ht : c.t = 1
  · unfold entry
    congr 1
    ext i l
    have hm := misses (h := 1) hk (r i)
    have h1 := oldBlock (h := 1) (k := k) (i := r i) he (le_refl 1)
    have hj := hc.2.1
    rw [ht] at hj
    rcases trace_kind hc ht with hq|hq
    · rw [hq] at hj
      simp [lift,liftCol,ht,hq,specialize,smaller,h1,hm,hj,(shift_strict (e 1) k).injective.eq_iff]
    · by_cases hz : c.j < b 1 3
      · simp [lift,liftCol,ht,hq,specialize,smaller,h1,hm,hz,(shift_strict (e 1) k).injective.eq_iff]
      · simp [lift,liftCol,ht,hq,specialize,smaller,h1,hm,hz,Nat.sub_add_cancel (not_lt.mp hz),
          (shift_strict (e 1) k).injective.eq_iff]
  · have h : lift e k a b c = liftCol (e 1) k c := by simp [lift,ht]
    rw [h,outside x (by simp [liftCol,ht])]
    exact trace_entry he hk x hc r

lemma lower_zero (hk : e 2 = e 1+k) (x : Frame ℤ) {c : Col}
    (hc : ColOK e 1 n a c) {s : Row 3} (hs : RowOK e 2 (n+k) s) :
    entry e (specialize e a b x) s (lift e k a b c) = 0 := by
  by_cases ht : c.t=1
  · obtain ⟨i,hi⟩ := hs.2.2 2 (by decide) le_rfl
    have hn : s i ≠ shift (e 1) k c.i := by
      intro h
      exact misses (h := 1) hk c.i (h ▸ hi)
    apply det_eq_zero_of_row_eq_zero i
    intro l
    have hj := hc.2.1
    rw [ht] at hj
    rcases trace_kind hc ht with hq|hq
    · rw [hq] at hj
      simp [lift,liftCol,ht,hq,hn,specialize,hj,hi]
    · rw [hq] at hj
      have hs' := hc.2.2.2.2.1 hq
      by_cases hz : c.j < b 1 3
      · by_cases hl : l=2 <;> simp [lift,liftCol,ht,hq,hn,specialize,hi,hz,hs',hl]
      · simp [lift,liftCol,ht,hq,hn,specialize,hj,hi,hz,Nat.sub_add_cancel (not_lt.mp hz)]
  · have h : lift e k a b c = liftCol (e 1) k c := by simp [lift,ht]
    rw [h,outside x (by simp [liftCol,ht])]
    exact zero_entry hk x hc hs

lemma right_entry (he0 : e 0 = 0) (x : Frame ℤ) {d : Col} (hd : ColOK e 2 n b d)
    (hb : ∀ q, b 2 q = a 0 q) (hl : b 1 3 ≤ a 1 1) (s : Row 3) :
    entry e (specialize e a b x) s (other a b d) = entry e (x ∘ res a) s d := by
  by_cases ht : d.t = 1
  · unfold entry
    congr 1
    ext i l
    have hj := hd.2.1
    rw [ht] at hj
    rcases other_kind hd ht with hq|hq|hq
    · simp [other,ht,hq,specialize,res,residual,
        show ¬ a 1 0 + b 1 3 + d.j < a 1 0 by omega,
        show a 1 0 + b 1 3 + d.j - b 1 3 = d.j + a 1 0 by omega]
    · simp [other,ht,hq,specialize,res,residual,
        show a 1 1 - b 1 3 + d.j + b 1 3 = d.j+a 1 1 by omega]
    · rw [hq] at hj
      by_cases hi : InBlock e 2 (s i) <;> by_cases ht' : InBlock e 1 (s i) <;>
        simp [other,ht,hq,specialize,res,hi,ht',hj,and_comm]
  · have h : other a b d = otherCol 1 a d := by simp [other,ht]
    have hout : (otherCol 1 a d).t ≠ 1 := by unfold otherCol; split <;> simp [ht]
    rw [h,outside x hout,residual_entry he0 x hd hb]
    simp [entry,res,ht]
end Tag

/-- Lift tagged partials through a second cut. -/
theorem glue_tag (he : Monotone e) (he0 : e 0 = 0) (hk : e 2 = e 1+k)
    (hb : ∀ q,b 2 q = a 0 q) (hz : b 0 3 = 0) (hl : b 1 3 ≤ a 1 1)
    (A : W e 1 n a u) (B : W e 2 (n+k) b v) :
    W e 1 (n+k) (tagJoin a b) (u+v) := by
  obtain ⟨r,c,hr,hc,x,hx⟩ := A
  obtain ⟨s,d,hs,hd,y,hy⟩ := B
  obtain ⟨z,hz₀,hz'⟩ := simultaneous _ _ e r c s d (smaller_recovers e 1 k c)
    (Tag.recover d hd hb hl) x y hx hy
  let f := fun i => shift (e 1) k ∘ r i
  let g := fun j => Tag.lift e k a b (c j)
  let g' := fun j => Tag.other a b (d j)
  let rr := Sum.elim f s
  let cc := Sum.elim g g'
  let E : Fin (u+v) ≃ Fin u ⊕ Fin v := finSumFinEquiv.symm
  refine ⟨rr ∘ E, cc ∘ E, ?_, ?_, Tag.specialize e a b z, ?_⟩
  · intro i
    simp only [Function.comp_apply]
    cases E i with
    | inl i => exact liftRow he (hr i)
    | inr i => exact ⟨(hs i).1,(hs i).2.1,fun t ht ht' => (hs i).2.2 t ht (by omega)⟩
  · intro j
    simp only [Function.comp_apply]
    cases E j with
    | inl j => exact Tag.lift_ok he (hc j)
    | inr j => exact Tag.other_ok (hd j) hb hz
  · have hmat : mat e (Tag.specialize e a b z) rr cc =
        fromBlocks (mat e (z ∘ smaller e 1 k) r c) (mat e (Tag.specialize e a b z) f g')
          0 (mat e (z ∘ Tag.res a) s d) := by
      ext i j
      cases i with
      | inl i =>
        cases j with
        | inl j => exact Tag.left_entry he hk z (hc j) (r i)
        | inr j => rfl
      | inr i =>
        cases j with
        | inl j => exact Tag.lower_zero hk z (hc j) (hs i)
        | inr j => exact Tag.right_entry he0 z (hd j) hb hl (s i)
    change ((mat e (Tag.specialize e a b z) rr cc).submatrix E E).det ≠ 0
    rw [det_submatrix_equiv_self,hmat,det_fromBlocks_zero₂₁]
    exact mul_ne_zero hz₀ hz'

#print axioms glue_tag
end TR31.CubeAnchor
