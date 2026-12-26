module
public import SP03.SymBoundaryStart
public import SP03.SymAffineRows
public import SP03.SymAffineKept

/-! Routing the 528 quadratic columns into projected pairs and triples.
Each column is either killed by a sign, already retained among the 433
words, or matched with a column in the square minor. -/
@[expose] public section
noncomputable section
namespace SP03.SymAffine.Third
open SymHidden Matrix
set_option maxHeartbeats 2000000

def width (c : Bool) := if c then 32 else 1

def letterNum (a : ℕ) : Var := ⟨a%32,by omega⟩
def pairIdx (a : ℕ) : Fin 528 := ⟨a%528,by omega⟩
def raw (c : Bool) (h j : ℕ) : List Var :=
  let w := SymBoundary.pair SymBoundary.Tables.cols (pairIdx j)
  let a := w.1
  let b := w.2
  let x := letterNum h
  if c then
    if x ≤ a then [x,a,b] else if x ≤ b then [a,x,b] else [a,b,x]
  else [a,b]

def pivot (cols : Array ℕ) (i : ℕ) := decode 3 (row cols i)
def kept (i : ℕ) := decode 3 (keptCode i)
def loc (l : Array ℕ) (h j : ℕ) := SymHidden.read (row l h) j

def code (a : Var) := (0xf59d10f59d10f59d10000000 >>> (3*a.val))%8

def bits (s t m : Bool) : ℕ :=
  (if s then 1 else 0) + (if t then 2 else 0) + (if m then 4 else 0)

def key : List Var → ℕ
  | [] => 0
  | a :: l => code a ^^^ key l

theorem key_eq (l : List Var) :
    key l = bits (odd SymmetricCut.Compressed.Marked.sign l) (odd tauBit l) (odd muBit l) := by
  have e : ∀ a, code a = bits (SymmetricCut.Compressed.Marked.sign a) (tauBit a) (muBit a) :=
    by decide +kernel
  have x : ∀ s t m i j k, bits s t m ^^^ bits i j k =
      bits (s ^^ i) (t ^^ j) (m ^^ k) := by decide +kernel
  induction l with
  | nil => rfl
  | cons a l ih => rw [key,e,ih,x,odd,odd,odd]

theorem key_joint (l : List Var) : (key l == 7) = jointWord l := by
  have e : ∀ s t m, (bits s t m == 7) = (s && t && m) := by decide +kernel
  rw [key_eq,e,jointWord]

def inputAt (c : Bool) (n : ℕ) (cols fwd rev : Array ℕ) (h j : ℕ) :=
    let x := raw c h j
    let i := loc fwd h j
    if i<n then (loc rev h i == j) && (x == pivot cols i)
    else if i<n+433 then x == kept (i-n)
    else !(key x == 7)

def inputCheck (c : Bool) (n : ℕ) (cols fwd rev : Array ℕ) (h : ℕ) :=
  all 528 (inputAt c n cols fwd rev h)

def indexed (c : Bool) (n : ℕ) (cols fwd rev : Array ℕ) (i : ℕ) :=
  inputAt c n cols fwd rev (i/528) (i%528)

theorem inputs {c : Bool} {n : ℕ} {cols fwd rev : Array ℕ}
    (e : between 0 (width c * 528) (indexed c n cols fwd rev)) :
    between 0 (width c) (inputCheck c n cols fwd rev) := by
  intro h _ hh
  apply whole
  intro j _ hj
  have t := e (528*h+j) (by omega) (by omega)
  rwa [indexed,show (528*h+j)/528=h by omega,show (528*h+j)%528=j by omega] at t

def outputCheck (n : ℕ) (fwd rev : Array ℕ) (h : ℕ) :=
  all n fun i =>
    let j := loc rev h i
    if j<528 then loc fwd h j == i else true

def factor (s : Array ℕ) (i : ℕ) := row s i / 64
def equation (s : Array ℕ) (i : ℕ) := row s i % 64

def actual (s rev : Array ℕ) (i t : ℕ) :=
  let j := loc rev (factor s i) t
  if j<528 then digit (row SymBoundary.Tables.G (equation s i)) j else 0

def minorCheck (c : Bool) (n : ℕ) (s rev a : Array ℕ) (i : ℕ) :=
  decide (factor s i < width c) &&
    all n fun t => actual s rev i t == SymHidden.read (row a i) t

/-- Weight gives a sharper bound for sparse input rows than the inner
dimension alone, which would only suffice up to 255. -/
def weight : ℕ → ℕ → ℕ
  | 0,_ => 0
  | k+1,w => weight k w + SymHidden.read w k

def wideCheck (n : ℕ) (a b : Array ℕ) (i : ℕ) :=
  decide (weight n (row a i) * 1024 < SymHidden.base) && right n a b i

theorem weight_ok (n w : ℕ) :
    weight n w = ∑ i : Fin n, SymHidden.read w i.val := by
  induction n with
  | zero => simp [weight]
  | succ n ih =>
    rw [weight,ih,Fin.sum_univ_castSucc]
    rfl

theorem wide_det {n : ℕ} {a b : Array ℕ} (e : between 0 n (wideCheck n a b)) :
    (mat n a).det ≠ 0 := by
  have bounds (i : ℕ) (h : i<n) := e i (Nat.zero_le _) h
  simp only [wideCheck,right,Bool.and_eq_true,decide_eq_true_eq] at bounds
  have h (i : ℕ) (u : i<n) := (bounds i u).2.1
  have z : mat n a * padded n b = 1 := by
    ext i j
    let w := row a i.val
    have bd (l : ℕ) (hl : l<n) : dot n w b l < SymHidden.base := by
      have g : dot n w b l ≤ weight n w * 1024 := by
        rw [weight_ok,Finset.sum_mul]
        apply Finset.sum_le_sum
        intro t _
        exact Nat.mul_le_mul_left _ ((fits_ok (h t.val t.isLt)).2 _ hl).le
      exact g.trans_lt (bounds i.val i.isLt).1
    have r := (bounds i.val i.isLt).2.2
    rw [contract_ok n n _ b h] at r
    have t := checkRow_ok bd r j.isLt
    simpa only [dot,Nat.cast_sum,Nat.cast_mul,Nat.zero_add,Fin.val_inj,
      Matrix.mul_apply,mat,padded,of_apply,Matrix.one_apply,w] using t
  exact Matrix.det_ne_zero_of_right_inverse z

structure Checked (c : Bool) (n : ℕ) (cols fwd rev s a b : Array ℕ) : Prop where
  forward : between 0 (width c) (inputCheck c n cols fwd rev)
  backward : between 0 (width c) (outputCheck n fwd rev)
  selected : between 0 n (minorCheck c n s rev a)
  inverse : between 0 n (wideCheck n a b)

#print axioms wide_det
end SP03.SymAffine.Third
end
