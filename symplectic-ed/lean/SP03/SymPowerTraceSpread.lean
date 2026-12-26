module
public import SP03.SymPowerTraceMasks

/-! A seven-step widening from 96 consecutive ten-bit coefficients
to 96 limbs with spacing 28. Each split separates the two halves
of every block. The mask test verifies each ten-bit window once. -/
@[expose] public section
namespace SP03.SymPower.Trace
open SymHidden
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000

def part (x b : ℕ) := (x >>> b) % (2^10)

def addr (level j : ℕ) :=
  let n := 2^(7-level)
  j/n*(28*n) + j%n*10

def step (n : ℕ) := 18 * 2^(6-n)

def maskTest (n j : ℕ) :=
  let a := addr n j
  let b := addr (n+1) j
  if a = b then (part (row low n) b == 1023) && (part (row high n) b == 0)
  else (part (row low n) b == 0) && (part (row high n) b == 1023) && (a + step n == b)

def stretch (x : ℕ) : ℕ → ℕ
  | 0 => x
  | n+1 => (stretch x n &&& row low n) ||| ((stretch x n <<< step n) &&& row high n)

theorem masks : all 7 (fun n => all 96 (maskTest n)) = true := by decide +kernel

theorem part_and (x y b : ℕ) : part (x &&& y) b = (part x b &&& part y b) := by
  rw [part,Nat.shiftRight_and_distrib,Nat.and_mod_two_pow]
  rfl

theorem part_or (x y b : ℕ) : part (x ||| y) b = (part x b ||| part y b) := by
  rw [part,Nat.shiftRight_or_distrib,Nat.or_mod_two_pow]
  rfl

theorem part_mask (x b : ℕ) : (part x b &&& 1023) = part x b :=
  Nat.and_two_pow_sub_one_of_lt_two_pow (n:=10) (Nat.mod_lt _ (by decide))

theorem stretch_ok (x n j : ℕ) (hn : n ≤ 7) (hj : j < 96) :
    part (stretch x n) (addr n j) = read x j := by
  induction n with
  | zero =>
    have e : addr 0 j = 10*j := by
      change j/128 * (28*128) + j%128 * 10 = _
      omega
    rw [stretch,e]
    rfl
  | succ n ih =>
    have e := each (each masks n hn) _ hj
    simp only [maskTest] at e
    rw [stretch,part_or,part_and,part_and]
    split at e
    · rename_i hab
      simp only [Bool.and_eq_true,beq_iff_eq] at e
      rw [e.1,e.2,Nat.and_zero,Nat.or_zero,part_mask,← hab]
      exact ih (by omega)
    simp only [Bool.and_eq_true,beq_iff_eq] at e
    rw [e.1.1,e.1.2,Nat.and_zero,Nat.zero_or,part_mask,← e.2,part,
      add_comm (addr n j),Nat.shiftRight_add,Nat.shiftLeft_shiftRight]
    exact ih (by omega)

def compare (v w : ℕ) := SymCubic.sameVec v (stretch w 7)

theorem compare_ok {v w : ℕ} (h : compare v w = true) (j : ℕ) (hj : j < 96) :
    (read w j : F) = (digit v j : F) := by
  have a := stretch_ok w 7 j le_rfl hj
  rw [show addr 7 j = 28*j by simp [addr,mul_comm j,Nat.mod_one]] at a
  have b := SymWord.valid_ok (SymWord.reduce_valid h) j hj
  have eq : read w j = digit (stretch w 7) j := by
    rw [← a,part,← Nat.mod_eq_of_lt b,digit,Nat.mod_mod_of_dvd _ (by decide : 1024 ∣ base)]
    rfl
  rw [eq]
  exact (SymWord.reduce_ok h j hj).symm

def block (v t : ℕ) := (v >>> (2688*t)) &&& ((1 <<< 2688)-1)
def blocks (v w : ℕ) := all 6 fun t => compare (block v t) (w >>> (960*t))

theorem ones : all 96 (fun j => digit ((1 <<< 2688)-1) j == base-1) = true := by
  decide +kernel

theorem block_ok (v t j : ℕ) (hj : j < 96) :
    digit (block v t) j = digit v (96*t+j) := by
  have z := beq_iff_eq.mp (each ones _ hj)
  have e : digit (block v t) j =
      digit (v >>> (2688*t)) j &&& digit ((1 <<< 2688)-1) j := by
    rw [block,digit,Nat.shiftRight_and_distrib,Nat.and_mod_two_pow]
    rfl
  rw [e,z,digit,digit,Nat.and_two_pow_sub_one_of_lt_two_pow (n:=28) (Nat.mod_lt _ (by decide)),
    ← Nat.shiftRight_add,show 2688*t+28*j=28*(96*t+j) by omega]

theorem blocks_ok {v w : ℕ} (h : blocks v w = true) (j : ℕ) (hj : j < 528) :
    (read w j : F) = (digit v j : F) := by
  have r := compare_ok (each h (j/96) (by omega)) (j%96) (by omega)
  rw [block_ok _ _ _ (by omega),Nat.div_add_mod,SymHidden.read,← Nat.shiftRight_add,
    show 960*(j/96)+10*(j%96)=10*j by omega] at r
  exact r

#print axioms blocks_ok
end SP03.SymPower.Trace
end
