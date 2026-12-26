module
public import SP03.SymRankFirst
public import SP03.SymRankLast

/-! Two packed products relate actual rows in the top degree-six
multiplication tables to the two nonsingular minors. The columns are
verified simultaneously by carry-free 28-bit integer arithmetic. -/
@[expose] public section
namespace SP03.SymAffine
open Matrix SymHidden
set_option maxHeartbeats 2000000

def matchRow : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => true
  | n+1,j,w,u,v =>
    ((w % base + read u j) % 1009 == read v j) &&
      matchRow n (j+1) (w >>> 28) u v

theorem match_ok {n j k u v : ℕ} {f : ℕ → ℕ} (h : ∀ l < n, f l < base)
    (c : matchRow n j (pack n f) u v = true) (hk : k < n) :
    (f k : F) + read u (j+k) = read v (j+k) := by
  induction n generalizing j k f with
  | zero => omega
  | succ n ih =>
    rw [matchRow,pack,Bool.and_eq_true,beq_iff_eq,Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (h 0 (by omega)),Nat.shiftRight_eq_div_pow,
      Nat.add_mul_div_left _ _ (by decide : 0<base),Nat.div_eq_of_lt (h 0 (by omega)),zero_add] at c
    cases k with
    | zero =>
      rw [Nat.add_zero,← Nat.cast_add,← ZMod.natCast_mod,c.1]
    | succ k =>
      rw [show j+k.succ = j+1+k by omega]
      exact ih (f:=fun l => f (l+1)) (fun l hl => h _ (by omega)) c.2 (by omega)

def checkProduct (n : ℕ) (a : ℕ → ℕ) (b : Array ℕ) (u v : ℕ → ℕ) (i : ℕ) :=
  fits n (row b i) && matchRow n 0 (contract n (a i) b) (u i) (v i)

def rows (n : ℕ) (a : ℕ → ℕ) : Matrix (Fin n) (Fin n) F :=
  of fun i j => read (a i.val) j.val

theorem product_ok {n : ℕ} {a u v : ℕ → ℕ} {b : Array ℕ}
    (lt : n < 256) (e : between 0 n (checkProduct n a b u v)) :
    rows n a * padded n b + rows n u = rows n v := by
  have h (i : ℕ) (w : i<n) := (Bool.and_eq_true_iff.mp (e i (Nat.zero_le _) w)).1
  ext i j
  have c := (Bool.and_eq_true_iff.mp (e i.val (Nat.zero_le _) i.isLt)).2
  rw [contract_ok n n _ b h] at c
  have t := match_ok (dot_lt lt _ b h) c j.isLt
  simpa only [dot,Nat.cast_sum,Nat.cast_mul,Nat.zero_add,Matrix.add_apply,
    Matrix.mul_apply,rows,padded,of_apply] using t

abbrev Size := Fin 220
abbrev Pivot := Fin 211
abbrev Extra := Fin 9
abbrev top := Matrix Size Size F

def leftRow (v : Array ℕ) (i : ℕ) :=
  if i < 211 then row v i else row SymRank.Last.a (i-211)

def shift (i : ℕ) := if i < 211 then row SymRank.Last.a i else 0

def target (v : Array ℕ) (i : ℕ) :=
  if i < 211 then row v i else row SymRank.Last.a i

def leftCheck (xv r : Array ℕ) :=
  checkProduct 220 (leftRow xv) SymRank.First.b (fun _ => 0) (row r)

def rightCheck (yu yv r : Array ℕ) :=
  checkProduct 220 (row r) yu shift (target yv)

def under (v : Array ℕ) : Matrix Pivot Size F :=
  of fun i j => read (row v i.val) j.val

def short (i : Extra) : Pivot := ⟨i.val,by omega⟩

structure Equations (xv yu yv r : Array ℕ) : Prop where
  x : ∀ i : Pivot, ∀ j : Size,
    (mat 220 r * SymRank.First.table) (Fin.castAdd 9 i) j = under xv i j
  y : ∀ i : Pivot, ∀ j : Size,
    (mat 220 r * padded 220 yu) (Fin.castAdd 9 i) j +
      SymRank.Last.table (Fin.castAdd 9 i) j = under yv i j
  t : ∀ i : Extra, ∀ j : Size,
    (mat 220 r * SymRank.First.table) (Fin.natAdd 211 i) j =
      SymRank.Last.table (Fin.castAdd 9 (short i)) j
  z : ∀ i : Extra, ∀ j : Size,
    (mat 220 r * padded 220 yu) (Fin.natAdd 211 i) j =
      SymRank.Last.table (Fin.natAdd 211 i) j

theorem recover {ι K : Type} [Fintype ι] [DecidableEq ι] [CommRing K]
    {A B H R : Matrix ι ι K} (inv : A * B = 1) (e : H * B = R) : R * A = H := by
  rw [← e,Matrix.mul_assoc,mul_eq_one_comm.mp inv,Matrix.mul_one]

theorem equations {xv yu yv r : Array ℕ} (l : between 0 220 (leftCheck xv r))
    (h : between 0 220 (rightCheck yu yv r)) : Equations xv yu yv r := by
  have inv : SymRank.First.table * padded 220 SymRank.First.b = 1 := by
    apply inverse_ok
    rw [check,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨⟨by decide,whole (fun i h k =>
      (Bool.and_eq_true_iff.mp (SymRank.First.products i h k)).1)⟩,
      whole (fun i h k => (Bool.and_eq_true_iff.mp (SymRank.First.products i h k)).2)⟩
  have e := product_ok (by decide : 220<256) l
  have readzero (j : ℕ) : SymHidden.read 0 j = 0 := by simp [SymHidden.read]
  have zero : rows 220 (fun _ => 0) = 0 := by ext i j; simp [rows,readzero]
  rw [zero,add_zero] at e
  have a : mat 220 r * SymRank.First.table = rows 220 (leftRow xv) := by
    change rows 220 (row r) * SymRank.First.table = _
    exact recover inv e
  have b : mat 220 r * padded 220 yu + rows 220 shift = rows 220 (target yv) :=
    product_ok (by decide : 220<256) h
  refine ⟨?_,?_,?_,?_⟩
  · intro i j
    rw [a]
    simp [rows,leftRow,i.isLt,under]
  · intro i j
    have g := congrArg (fun m : top => m (Fin.castAdd 9 i) j) b
    simpa [rows,shift,target,i.isLt,under,SymRank.Last.table,mat] using g
  · intro i j
    rw [a]
    simp [rows,leftRow,short,SymRank.Last.table,mat,show ¬ 211 + i.val < 211 by omega]
  · intro i j
    have g := congrArg (fun m : top => m (Fin.natAdd 211 i) j) b
    simpa [rows,shift,target,SymRank.Last.table,mat,show ¬ 211 + i.val < 211 by omega,readzero] using g

#print axioms equations
end SP03.SymAffine
