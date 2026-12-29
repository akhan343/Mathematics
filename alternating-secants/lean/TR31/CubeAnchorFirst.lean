module

public import TR31.CubeAnchorStep

/-!
# Gluing cubic trace and carrier witnesses into full tangents

The free partial frame in the trace and the free carrier in the residual
are realized by a single frame in the target. Their first two columns
agree off the inserted block and vanish on that block. The third column
is unrestricted, since a partial trace column always replaces it.
-/

@[expose] public section
namespace TR31.CubeAnchor
open Matrix
open Split (InBlock Row RowOK shift shift_strict misses liftRow)

variable {n k u v f c x : ℕ} {e : ℕ → ℕ}

/-- Full frames and partial frames in the trace. -/
def traceCounts (f c : ℕ) : Counts :=
  fun t q => if t = 0 then if q = 0 then f else if q = 1 then c else 0 else 0

/-- Full trace frames tagged on the first block, together with free full
frames and free carriers. -/
def residualCounts (f c x : ℕ) : Counts :=
  fun t q =>
    if t = 1 ∧ q = 0 then f
    else if t = 0 ∧ q = 2 then c
    else if t = 0 ∧ q = 0 then x else 0

namespace First

lemma trace_data {d : Col} (hd : ColOK e 0 n (traceCounts f c) d) :
    d.t = 0 ∧ (d.q = 0 ∧ d.j < f ∨ d.q = 1 ∧ d.j < c ∧ d.l = 2) := by
  have ht := Nat.eq_zero_of_le_zero hd.1
  have hj := hd.2.1
  simp only [traceCounts,ht,ite_true] at hj
  refine ⟨ht,?_⟩
  split at hj
  · exact .inl ⟨by assumption,hj⟩
  split at hj
  · exact .inr ⟨by assumption,hj,hd.2.2.2.2.1 (by assumption)⟩
  omega

lemma residual_data {d : Col} (hd : ColOK e 1 n (residualCounts f c x) d) :
    (d.t = 1 ∧ d.q = 0 ∧ d.j < f) ∨ (d.t = 0 ∧ d.q = 2 ∧ d.j < c) ∨
      (d.t = 0 ∧ d.q = 0 ∧ d.j < x) := by
  have hj := hd.2.1
  unfold residualCounts at hj
  split_ifs at hj <;> grind

/-- Indices in the target are successive intervals of lengths f, c, x. -/
def traceCol (e : ℕ → ℕ) (k f : ℕ) (d : Col) : Split.Col 3 :=
  ⟨0, if d.q = 0 then d.j else d.j+f, shift (e 0) k d.i, d.l⟩

def residualCol (f c : ℕ) (d : Col) : Split.Col 3 :=
  ⟨0, if d.t = 1 then d.j else if d.q = 2 then d.j+f else d.j+(f+c), d.i, d.l⟩

def smaller (e : ℕ → ℕ) (k f : ℕ) : Var → Split.Var 3 :=
  fun (_,q,j,i,l) => (0, if q = 0 then j else j+f, shift (e 0) k i, l)

def residual (f c : ℕ) : Var → Split.Var 3 :=
  fun (t,q,j,i,l) => (0, if t = 1 then j else if q = 2 then j+f else j+(f+c), i,l)

def spec (e : ℕ → ℕ) (f c : ℕ) (z : Split.Frame 3 ℤ) : Split.Frame 3 ℤ :=
  fun (t,j,i,l) => if (j < f ∨ j < f+c ∧ l ≠ 2) ∧ InBlock e 1 i then 0 else z (t,j,i,l)

lemma trace_recovers (k : ℕ) {d : Fin u → Col}
    (hd : ∀ j, ColOK e 0 n (traceCounts f c) (d j)) : Recovers (smaller e k f) d := by
  refine ⟨fun (_,j,i,l) =>
    (0,if j < f then 0 else 1,if j < f then j else j-f,if i < e 0 then i else i-k,l),?_⟩
  intro j i l
  have hshift : (if shift (e 0) k i < e 0 then shift (e 0) k i
      else shift (e 0) k i-k) = i := by
    unfold shift
    split_ifs <;> omega
  obtain ⟨ht,hq⟩ := trace_data (hd j)
  rcases hq with ⟨hq,hj⟩ | ⟨hq,hj,-⟩
  · simp [smaller,ht,hq,hj,hshift]
  · simp [smaller,ht,hq,hshift]

lemma residual_recovers {d : Fin v → Col}
    (hd : ∀ j, ColOK e 1 n (residualCounts f c x) (d j)) : Recovers (residual f c) d := by
  refine ⟨fun (_,j,i,l) =>
    if j < f then (1,0,j,i,l)
    else if j < f+c then (0,2,j-f,i,l) else (0,0,j-(f+c),i,l),?_⟩
  intro j i l
  rcases residual_data (hd j) with ⟨ht,hq,hj⟩ | ⟨ht,hq,hj⟩ | ⟨ht,hq,hj⟩
  · simp [residual,ht,hq,hj]
  · simp [residual,ht,hq,show (d j).j+f < f+c by omega]
  · simp [residual,ht,hq,show ¬(d j).j+(f+c) < f by omega]

lemma trace_ok {d : Col} (hd : ColOK e 0 n (traceCounts f c) d) :
    Split.ColOK e 0 (n+k) (fun _ => f+c+x) (traceCol e k f d) := by
  refine ⟨le_rfl,?_,?_,by simp [traceCol]⟩
  · rcases (trace_data hd).2 with ⟨hq,hj⟩ | ⟨hq,hj,-⟩ <;>
      simp only [traceCol,hq] <;> split_ifs <;> grind
  · have := hd.2.2.1
    simp only [traceCol,shift]
    split <;> omega

lemma residual_ok {d : Col} (hd : ColOK e 1 n (residualCounts f c x) d) :
    Split.ColOK e 0 n (fun _ => f+c+x) (residualCol f c d) := by
  refine ⟨le_rfl,?_,hd.2.2.1,by simp [residualCol]⟩
  rcases residual_data hd with ⟨ht,hq,hj⟩ | ⟨ht,hq,hj⟩ | ⟨ht,hq,hj⟩ <;>
    simp [residualCol,ht,hq] <;> omega

lemma trace_entry (hk : e 1 = e 0 + k) (z : Split.Frame 3 ℤ)
    {d : Col} (hd : ColOK e 0 n (traceCounts f c) d) (r : Row 3) :
    Split.entry e (spec e f c z) (shift (e 0) k ∘ r) (traceCol e k f d) =
      entry e (z ∘ smaller e k f) r d := by
  unfold Split.entry entry
  congr 1
  ext i l
  have hshift := misses (h := 0) hk (r i)
  have hem (i : ℕ) : ¬InBlock e 0 i := by simp [InBlock]
  obtain ⟨ht,hq⟩ := trace_data hd
  rcases hq with ⟨hq,-⟩ | ⟨hq,-⟩ <;>
    simp [traceCol,ht,hq,hem,hshift,spec,smaller,(shift_strict (e 0) k).injective.eq_iff]

lemma zero_entry (hk : e 1 = e 0 + k) (z : Split.Frame 3 ℤ)
    {d : Col} (hd : ColOK e 0 n (traceCounts f c) d)
    {s : Row 3} (hs : RowOK e 1 (n+k) s) :
    Split.entry e (spec e f c z) s (traceCol e k f d) = 0 := by
  obtain ⟨i,hi⟩ := hs.2.2 1 (by decide) le_rfl
  have hne : s i ≠ shift (e 0) k d.i := by
    intro heq
    exact misses (h := 0) hk d.i (heq ▸ hi)
  apply det_eq_zero_of_row_eq_zero i
  intro l
  rcases (trace_data hd).2 with ⟨hq,hj⟩ | ⟨hq,hj,hl⟩
  · simp [traceCol,spec,hi,hne,hq,hj]
  · by_cases h3 : l = 2 <;>
      simp [traceCol,spec,hi,hne,hq,hl,h3,show d.j+f < f+c by omega]

lemma residual_entry (z : Split.Frame 3 ℤ) {d : Col}
    (hd : ColOK e 1 n (residualCounts f c x) d) (s : Row 3) :
    Split.entry e (spec e f c z) s (residualCol f c d) =
      entry e (z ∘ residual f c) s d := by
  unfold Split.entry entry
  congr 1
  ext i l
  have hem : ¬InBlock e 0 (s i) := by simp [InBlock]
  rcases residual_data hd with ⟨ht,hq,hj⟩ | ⟨ht,hq,hj⟩ | ⟨ht,hq,hj⟩
  · simp [residualCol,ht,hq,hj,spec,residual,hem]
  · simp [residualCol,ht,hq,spec,residual,hem,show d.j+f < f+c by omega]
  · simp [residualCol,ht,hq,spec,residual,hem,show ¬d.j+(f+c) < f by omega]

end First

/-- Replace each trace partial and residual carrier by one full frame.
In the resulting ordinary witness all f+c+x frames are free. -/
theorem glue_first (he : Monotone e) (_he0 : e 0 = 0) (hk : e 1 = e 0 + k)
    (A : W e 0 n (traceCounts f c) u)
    (B : W e 1 (n+k) (residualCounts f c x) v) :
    Split.W 3 e 0 (n+k) (fun _ => f+c+x) (u+v) := by
  obtain ⟨r,d,hr,hd,y,hy⟩ := A
  obtain ⟨s,g,hs,hg,w,hw⟩ := B
  obtain ⟨z,hz,hz'⟩ := simultaneous _ _ e r d s g (First.trace_recovers k hd)
    (First.residual_recovers hg) y w hy hw
  let r' := fun i => shift (e 0) k ∘ r i
  let d' := fun j => First.traceCol e k f (d j)
  let g' := fun j => First.residualCol f c (g j)
  let rr := Sum.elim r' s
  let cc := Sum.elim d' g'
  let E : Fin (u+v) ≃ Fin u ⊕ Fin v := finSumFinEquiv.symm
  refine ⟨rr ∘ E, cc ∘ E, ?_, ?_, First.spec e f c z, ?_⟩
  · intro i
    simp only [Function.comp_apply]
    cases E i with
    | inl i => exact liftRow he (hr i)
    | inr i => exact ⟨(hs i).1,(hs i).2.1,by intros; omega⟩
  · intro j
    simp only [Function.comp_apply]
    cases E j with
    | inl j => exact First.trace_ok (hd j)
    | inr j => exact First.residual_ok (hg j)
  · have hmat : Split.mat e (First.spec e f c z) rr cc =
        fromBlocks (mat e (z ∘ First.smaller e k f) r d)
          (Split.mat e (First.spec e f c z) r' g') 0
          (mat e (z ∘ First.residual f c) s g) := by
      ext i j
      cases i with
      | inl i =>
        cases j with
        | inl j => exact First.trace_entry hk z (hd j) (r i)
        | inr j => rfl
      | inr i =>
        cases j with
        | inl j => exact First.zero_entry hk z (hd j) (hs i)
        | inr j => exact First.residual_entry z (hg j) (s i)
    change ((Split.mat e (First.spec e f c z) rr cc).submatrix E E).det ≠ 0
    rw [det_submatrix_equiv_self,hmat,det_fromBlocks_zero₂₁]
    exact mul_ne_zero hz hz'

end TR31.CubeAnchor
