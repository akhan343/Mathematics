module
public import SP03.SymAffineHighLanes

/-! A rectangular certificate for all inner dimensions through 16000.
The right table is scanned as a list. Each left row contracts with these
whole packed words, without a separate lookup for each output column. -/
@[expose] public section
namespace SP03.SymAffine.High.Dense
open Matrix
open SymHidden (F read between)
set_option maxHeartbeats 1400000
set_option maxRecDepth 10000

def contract : ℕ → List ℕ → ℕ
  | _, [] => 0
  | w, x::xs => w%1024 * x + contract (w >>> 10) xs

def rightOK (k m : ℕ) (b : Array ℕ) :=
  (b.size == k) && b.toList.all (valid m 1023)

def check (m : ℕ) (a : ℕ → ℕ) (b : Array ℕ) (c : ℕ → ℕ) (i : ℕ) :=
  agrees m (contract (a i) b.toList) (c i)

def index (b : List ℕ) (i : ℕ) := b[i]?.getD 0

def dot (k w : ℕ) (b : List ℕ) (j : ℕ) :=
  ∑ i : Fin k, read w i.val * lane (index b i.val) j

theorem read_next (w j : ℕ) : read w (j+1) = read (w >>> 10) j := by
  rw [SymHidden.read,SymHidden.read,show 10*(j+1) = 10+10*j by omega,Nat.shiftRight_add]

theorem contract_ok {k m : ℕ} {b : List ℕ} (hk : b.length = k)
    (h : b.all (valid m 1023) = true) (w : ℕ) :
    contract w b = pack m (dot k w b) := by
  induction b generalizing k w with
  | nil =>
    subst k
    have z : dot ([] : List ℕ).length w [] = fun _ => 0 := by funext j; simp [dot]
    rw [contract,z,pack_zero]
  | cons x xs ih =>
    cases k with
    | zero => simp at hk
    | succ k =>
      have hs : xs.length = k := by simpa using hk
      rw [List.all_cons,Bool.and_eq_true] at h
      have a := (valid_ok h.1 (by decide)).1
      rw [contract,ih hs h.2,add_comm]
      conv => lhs; rhs; rhs; rw [a]
      rw [pack_add]
      apply congrArg (pack m)
      funext j
      rw [dot,dot,Fin.sum_univ_succ,add_comm]
      simp only [Fin.val_zero,Fin.val_succ,read_next]
      rfl

theorem dot_bound {k m : ℕ} {b : List ℕ} (hk : b.length = k)
    (h : b.all (valid m 1023) = true) (small : k ≤ 16000) (w j : ℕ) (hj : j<m) :
    dot k w b j < base := by
  have g : dot k w b j ≤ ∑ _ : Fin k, 1024 * 1024 := by
    refine Finset.sum_le_sum fun i _ => Nat.mul_le_mul
      (Nat.mod_lt _ (by decide : 0 < 1024)).le ?_
    have hi : i.val < b.length := hk.symm ▸ i.isLt
    have a := List.all_eq_true.mp h _ (List.getElem_mem hi)
    rw [index,getElem?_pos b i.val hi,Option.getD_some]
    exact ((valid_ok a (by decide)).2 j hj).trans (by decide)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at g
  change _ < 17179869184
  omega

variable {n k m : ℕ}
def matrix10 (a : ℕ → ℕ) : Matrix (Fin n) (Fin m) F :=
  of fun i j => read (a i.val) j.val

def matrix34 (a : ℕ → ℕ) : Matrix (Fin n) (Fin m) F :=
  of fun i j => lane (a i.val) j.val

abbrev mat10 (a : Array ℕ) : Matrix (Fin n) (Fin m) F := matrix10 (SymHidden.row a)
abbrev mat34 (a : Array ℕ) : Matrix (Fin n) (Fin m) F := matrix34 (SymHidden.row a)

theorem cert {a c : ℕ → ℕ} {b : Array ℕ} (small : k ≤ 16000)
    (hb : rightOK k m b = true) (eq : between 0 n (check m a b c)) :
    (matrix10 a : Matrix (Fin n) (Fin k) F) * mat34 b = (matrix34 c : Matrix (Fin n) (Fin m) F) := by
  rw [rightOK,Bool.and_eq_true,beq_iff_eq] at hb
  have len : b.toList.length = k := by rw [Array.length_toList,hb.1]
  ext i j
  have e := eq i.val (Nat.zero_le _) i.isLt
  rw [check,contract_ok len hb.2] at e
  have r := agrees_ok e (dot_bound len hb.2 small _) j.isLt
  simpa only [dot,Nat.cast_sum,Nat.cast_mul,Matrix.mul_apply,mat34,matrix10,matrix34,
    of_apply,index,SymHidden.row,Array.getElem?_toList] using r

def unit (i : ℕ) := 1 <<< (34*i)

theorem identity : (matrix34 unit : Matrix (Fin n) (Fin n) F) = 1 := by
  ext i j
  rw [matrix34,of_apply,Matrix.one_apply,unit,lane]
  by_cases h : i=j
  · simp [h,base]
  rw [ite_eq_right h]
  have t : ((1:ℕ) <<< (34*i.val) >>> (34*j.val)) % base = 0 := by
    apply Nat.eq_of_testBit_eq
    intro l
    simp only [base,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,Nat.shiftLeft_eq,
      one_mul,Nat.zero_testBit,Nat.testBit_two_pow]
    have ne : i.val ≠ j.val := mt Fin.ext h
    by_cases a : l<34
    · have c : 34*i.val ≠ 34*j.val+l := by omega
      simp [c]
    simp [a]
  rw [t,Nat.cast_zero]

theorem det {a : ℕ → ℕ} {b : Array ℕ} (small : n ≤ 16000)
    (hb : rightOK n n b = true) (eq : between 0 n (check n a b unit)) :
    (matrix10 a : Matrix (Fin n) (Fin n) F).det ≠ 0 := by
  let : Fact (1 < 1009) := ⟨by decide⟩
  exact Matrix.det_ne_zero_of_right_inverse ((cert small hb eq).trans identity)

#print axioms cert
#print axioms det
end SP03.SymAffine.High.Dense
end
