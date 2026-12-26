module
public import SP03.SymHiddenRank
public meta import Lean.Elab.Command

/-! Decoding the degree-three multiplication matrices. The moving
variables are numbered 0 through 20. A quadratic coefficient table uses
the index 21*i+j. A cubic row records one quadratic and one multiplier.
Only the original quadratic entries are used. -/
@[expose] public section
namespace SP03.SymHidden
open Matrix
set_option maxHeartbeats 2000000

def between (lo hi : ℕ) (p : ℕ → Bool) : Prop :=
  ∀ i, lo ≤ i → i < hi → p i = true

theorem segment {lo hi : ℕ} {p : ℕ → Bool}
    (e : all (hi-lo) (fun j => p (lo+j)) = true) : between lo hi p := by
  intro i h k
  simpa only [Nat.add_sub_of_le h] using each e (i-lo) (by omega)

theorem join {lo mid hi : ℕ} {p : ℕ → Bool}
    (a : between lo mid p) (b : between mid hi p) : between lo hi p := by
  intro i h k
  exact (lt_or_ge i mid).elim (a i h) (fun u => b i u k)

open Lean in
/-- Prove `between lo hi p` in independent kernel checks of at most
`step` inputs each. The half-open intervals partition `[lo, hi)`. A
balanced tree of `join` applications keeps the final proof shallow. -/
macro "check_between " label:ident "[" lo:num ":" hi:num ":" step:num "]" p:term : command => do
  let (first, last, stride) := (lo.getNat, hi.getNat, step.getNat)
  unless first < last && stride > 0 do
    Macro.throwError "expected a nonempty interval and positive step"
  let mut cmds := #[]
  let mut proofs : Array Term := #[]
  for i in [:(last - first + stride - 1) / stride] do
    let start := first + i * stride
    let a := Syntax.mkNumLit (toString start)
    let b := Syntax.mkNumLit (toString (min last (start + stride)))
    let part := mkIdent (label.getId.appendAfter s!"_part{start}")
    let cmd ← `(private theorem $part : between $a $b $p :=
      segment (by decide +kernel))
    cmds := cmds.push cmd.raw
    proofs := proofs.push (← `($part))
  for _ in [:proofs.size] do
    if proofs.size == 1 then break
    let mut next := #[]
    for i in [:proofs.size:2] do
      if i+1 < proofs.size then
        next := next.push (← `(join $(proofs[i]!) $(proofs[i+1]!)))
      else
        next := next.push proofs[i]!
    proofs := next
  let cmd ← `(theorem $label : between $lo $hi $p := $(proofs[0]!))
  return ⟨mkNullNode (cmds.push cmd.raw)⟩

theorem whole {n : ℕ} {p : ℕ → Bool} (a : between 0 n p) : all n p=true :=
  List.all_eq_true.mpr fun i h => a i (Nat.zero_le _) (List.mem_range.mp h)

def right (n : ℕ) (a b : Array ℕ) (i : ℕ) :=
  fits n (row b i) && checkRow n i 0 (contract n (row a i) b)

theorem right_det {n : ℕ} {a b : Array ℕ}
    (lt : n < 256) (e : between 0 n (right n a b)) : (mat n a).det ≠ 0 := by
  apply det_ok (b:=b)
  rw [check,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨lt,whole (fun i h k => (Bool.and_eq_true_iff.mp (e i h k)).1)⟩,
    whole (fun i h k => (Bool.and_eq_true_iff.mp (e i h k)).2)⟩

def first (w : ℕ) := w%32
def second (w : ℕ) := w/32%32
def third (w : ℕ) := w/1024

def coeff (q : Array ℕ) (r i j : ℕ) := read (row q r) (21*i+j)
def twice (q : Array ℕ) (r w : ℕ) := coeff q r (first w) (second w)

def times (q : Array ℕ) (r w : ℕ) : ℕ :=
  let m := r/128
  let k := r%128
  let a := first w
  let b := second w
  let c := third w
  if m=a then coeff q k b c
  else if m=b then coeff q k a c
  else if m=c then coeff q k a b
  else 0

def minor (n : ℕ) (f : ℕ → ℕ → ℕ) (u v : Array ℕ) : Matrix (Fin n) (Fin n) F :=
  of fun i j => f (row u i.val) (row v j.val)

def compare (n : ℕ) (f : ℕ → ℕ → ℕ) (u v a : Array ℕ) (i : ℕ) :=
  all n fun j => f (row u i) (row v j) == read (row a i) j

theorem minor_det {n : ℕ} {f : ℕ → ℕ → ℕ} {u v a b : Array ℕ}
    (lt : n < 256) (e : between 0 n (right n a b))
    (d : between 0 n (compare n f u v a)) : (minor n f u v).det ≠ 0 := by
  have same : minor n f u v = mat n a := by
    apply Matrix.ext
    intro i j
    exact congrArg (fun z : ℕ => (z:F))
      (beq_iff_eq.mp (each (d i.val (Nat.zero_le _) i.isLt) j.val j.isLt))
  rw [same]
  exact right_det lt e

def tag (i : ℕ) : ℕ :=
  row #[16,8,24,2,18,10,26,16,8,24,2,18,10,26,16,8,24,2,18,10,26] i

def pairs (g : ℕ) : List ℕ :=
  (List.range 21).flatMap fun a =>
    ((List.range 21).filter fun b => a ≤ b ∧ (tag a ^^^ tag b) = g).map
      fun b => a + 32*b

theorem pairs_of {g a b : ℕ} (i : a ≤ b) (j : b < 21)
    (t : (tag a ^^^ tag b) = g) : a + 32*b ∈ pairs g := by
  apply List.mem_flatMap.mpr
  refine ⟨a,List.mem_range.mpr (by omega),?_⟩
  exact List.mem_map.mpr ⟨b,List.mem_filter.mpr ⟨List.mem_range.mpr j,decide_eq_true ⟨i,t⟩⟩,rfl⟩

def triples (g : ℕ) : List ℕ :=
  (List.range 21).flatMap fun a =>
    (List.range 21).flatMap fun b =>
      if a ≤ b then
        ((List.range 21).filter fun c => b ≤ c ∧ (tag a ^^^ tag b ^^^ tag c) = g).map
          fun c => a + 32*b + 1024*c
      else []

theorem triples_of {g a b c : ℕ} (i : a ≤ b) (j : b ≤ c) (k : c < 21)
    (t : (tag a ^^^ tag b ^^^ tag c) = g) : a + 32*b + 1024*c ∈ triples g := by
  apply List.mem_flatMap.mpr
  refine ⟨a,List.mem_range.mpr (by omega),List.mem_flatMap.mpr ⟨b,List.mem_range.mpr (by omega),?_⟩⟩
  rw [ite_eq_left i]
  exact List.mem_map.mpr ⟨c,List.mem_filter.mpr ⟨List.mem_range.mpr k,decide_eq_true ⟨j,t⟩⟩,rfl⟩

#print axioms minor_det
end SP03.SymHidden
