module
public import TR31.CubeAnchorCore
public import TR31.WordCubic

/-!
# Connecting packed cubic determinants to mixed witnesses

Each frame carries a tag, kind, and ordinal. The packed group offsets
provide a left inverse on all used frame numbers. The checks include
the two types of zero constraints and every slot restriction.
-/

@[expose] public section
namespace TR31.CubeAnchor
open Matrix
open Split (InBlock RowOK)
open TR31.Small (digit)

def keyTag (keys j : ℕ) := digit keys (3*j)
def keyKind (keys j : ℕ) : Fin 4 :=
  ⟨digit keys (3*j+1)%4, Nat.mod_lt _ (by decide)⟩
def keyIndex (keys j : ℕ) := digit keys (3*j+2)
def frameId (starts t : ℕ) (q : Fin 4) (j : ℕ) := digit starts (4*t+q.val)+j

def pick (d : Word.T) (keys j : ℕ) : Col :=
  let z := Word.cols d j
  ⟨keyTag keys z,keyKind keys z,keyIndex keys z,Word.coord d j,Word.slot d j⟩

def WordOK (d : Word.T) (keys starts : ℕ) (e : ℕ → ℕ) (h n t m : ℕ)
    (a : Counts) : Prop :=
  (∀ i : Fin m, ∀ b : Fin (h+1), 0 < b.val → ∃ l, InBlock e b (Word.row d i l)) ∧
  (∀ j : Fin m, Word.cols d j < t ∧ ColOK e h n a (pick d keys j)) ∧
  (∀ z : Fin t,
    frameId starts (keyTag keys z) (keyKind keys z) (keyIndex keys z) = z.val ∧
    ∀ i : Fin n, ∀ l : Fin 3,
      InBlock e (keyTag keys z) i.val ∨ (2 ≤ (keyKind keys z).val ∧ l ≠ 2 ∧
        InBlock e ((keyKind keys z).val-1) i.val) → Word.val d n z i l = 0)

theorem of_raw (d : Word.T) (keys starts : ℕ) (e : ℕ → ℕ) (h n t m : ℕ)
    (a : Counts)
    (hr : ∀ i : Fin m, StrictMono (Word.row d i) ∧ ∀ l, Word.row d i l < n)
    (ho : WordOK d keys starts e h n t m a) (hd : (Word.raw d n m).det ≠ 0) :
    W e h n a m := by
  let x : Frame ℤ := fun (b,q,j,i,l) => Word.val d n (frameId starts b q j) i l
  let r : Fin m → Split.Row 3 := fun i => Word.row d i
  let c : Fin m → Col := fun j => pick d keys j
  refine ⟨r,c,fun i => ⟨(hr i).1,(hr i).2,fun b hb hb' =>
    ho.1 i ⟨b,by omega⟩ hb⟩,fun j => (ho.2.1 j).2,x,?_⟩
  suffices mat e x r c = Word.raw d n m by rwa [this]
  ext i j
  change entry e x (Word.row d i) (pick d keys j) = _
  rw [Word.raw,Matrix.of_apply]
  unfold entry
  congr 1
  ext k l
  let z : Fin t := ⟨Word.cols d j,(ho.2.1 j).1⟩
  let b : Fin n := ⟨Word.row d i k,(hr i).2 k⟩
  have hz := (ho.2.2 z).1
  have hb := (ho.2.2 z).2 b l
  dsimp only [z,b] at hz hb
  simp only [Matrix.of_apply,pick,x,hz]
  split
  · rfl
  split
  · next h => rw [hb h,Nat.cast_zero]
  · rfl

#print axioms of_raw
end TR31.CubeAnchor
