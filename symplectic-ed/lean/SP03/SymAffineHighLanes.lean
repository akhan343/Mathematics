module
public import SP03.SymHiddenMinors

/-! Carry-free 34-bit lanes for rectangular matrix products. Each result
digit is certified by an equality of natural numbers against a ten-bit
residue and a 24-bit quotient. -/
@[expose] public section
namespace SP03.SymAffine.High.Dense
open SymHidden (F)
set_option maxHeartbeats 1500000

abbrev base : ℕ := 2^34
def lane (w j : ℕ) := (w >>> (34*j)) % base
def mask (n c : ℕ) := (((1 : ℕ) <<< (34*n))-1)/(base-1)*c
def valid (n c w : ℕ) := (w &&& mask n c) == w
def agrees (n w c : ℕ) :=
  let q := (w-c)/1009
  valid n 1023 c && valid n 16777215 q && (w == c + 1009*q)

def pack : ℕ → (ℕ → ℕ) → ℕ
  | 0,_ => 0
  | n+1,f => f 0 + base * pack n (fun k => f (k+1))

theorem pack_zero (n : ℕ) : pack n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pack,ih,mul_zero,zero_add]

theorem pack_add (n c : ℕ) (f g : ℕ → ℕ) :
    pack n f + c * pack n g = pack n (fun j => f j + c*g j) := by
  induction n generalizing f g with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack,pack,pack,Nat.mul_add,add_add_add_comm,mul_left_comm c base,← Nat.mul_add,ih]

theorem mask_pack (n c : ℕ) : mask n c = pack n (fun _ => c) := by
  have geom (m : ℕ) : (base-1)*pack m (fun _ => 1) + 1 = base^m := by
    induction m with
    | zero => simp [pack]
    | succ m ih =>
      rw [pack,pow_succ,← ih]
      change (17179869184-1)*(1 + 17179869184*_) + 1 = ((17179869184-1)*_+1)*17179869184
      omega
  have mul (m : ℕ) : pack m (fun _ => 1) * c = pack m (fun _ => c) := by
    induction m with
    | zero => simp [pack]
    | succ m ih => rw [pack,pack,add_mul,one_mul,mul_assoc,ih]
  rw [mask,Nat.shiftLeft_eq,one_mul,pow_mul,← geom,natAdd]
  exact mul n
where
  natAdd (z : ℕ) : ((base-1)*z + 1 - 1)/(base-1) = z := by
    rw [Nat.add_sub_cancel,Nat.mul_div_cancel_left _ (by decide)]

theorem lane_next (w j : ℕ) : lane w (j+1) = lane (w >>> 34) j := by
  rw [lane,lane,show 34*(j+1) = 34+34*j by omega,Nat.shiftRight_add]

theorem valid_ok {n c w : ℕ} (h : valid n c w = true) (hc : c < base) :
    w = pack n (lane w) ∧ ∀ j < n, lane w j ≤ c := by
  rw [valid,mask_pack,beq_iff_eq] at h
  induction n generalizing w with
  | zero =>
    simp only [pack,Nat.and_zero] at h
    exact ⟨h.symm,by omega⟩
  | succ n ih =>
    rw [pack] at h
    have s := congrArg (fun m : ℕ => m >>> 34) h
    rw [Nat.shiftRight_and_distrib,
      show (c + base * pack n (fun _ => c)) >>> 34 = pack n (fun _ => c) by
        rw [Nat.shiftRight_eq_div_pow,Nat.add_mul_div_left _ _ (by decide : 0<base),
          Nat.div_eq_of_lt hc,zero_add]] at s
    obtain ⟨a,b⟩ := ih s
    constructor
    · rw [pack,funext (lane_next w),← a]
      change w = w%base + base*(w >>> 34)
      rw [Nat.shiftRight_eq_div_pow]
      exact (Nat.mod_add_div _ _).symm
    · intro j hj
      cases j with
      | zero =>
        have t := congrArg (fun m => m % base) h
        rw [Nat.and_mod_two_pow,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hc] at t
        change w % base ≤ c
        rw [← t]
        exact Nat.and_le_right
      | succ j => rw [lane_next]; exact b _ (by omega)

theorem lane_pack {n : ℕ} {f : ℕ → ℕ} (h : ∀ i < n, f i < base) {i : ℕ} (hi : i<n) :
    lane (pack n f) i = f i := by
  induction n generalizing i f with
  | zero => omega
  | succ n ih =>
    have e := h 0 (by omega)
    cases i with
    | zero => simp [lane,pack,Nat.mod_eq_of_lt e]
    | succ i =>
      rw [lane_next,pack,Nat.shiftRight_eq_div_pow,
        Nat.add_mul_div_left _ _ (by decide : 0<base),Nat.div_eq_of_lt e,zero_add]
      exact ih (f:=fun j => f (j+1)) (fun _ u => h _ (by omega)) (by omega)

theorem agrees_ok {n c : ℕ} {f : ℕ → ℕ} (h : agrees n (pack n f) c = true)
    (hf : ∀ j<n, f j < base) {i : ℕ} (hi : i<n) : (f i : F) = lane c i := by
  let q := (pack n f-c)/1009
  have e : (valid n 1023 c = true ∧ valid n 16777215 q = true) ∧
      pack n f = c + 1009*q := by simpa only [agrees,Bool.and_eq_true,beq_iff_eq] using h
  obtain ⟨a,b⟩ := valid_ok e.1.1 (by decide)
  obtain ⟨r,s⟩ := valid_ok e.1.2 (by decide)
  have t := e.2
  rw [r,a,pack_add] at t
  have bound (j : ℕ) (hj : j<n) : lane c j + 1009 * lane q j < base := by
    specialize b j hj
    specialize s j hj
    change _ < 17179869184
    omega
  have z : (1009 : F) = 0 := by decide
  rw [← lane_pack hf hi,t,lane_pack bound hi,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,z,
    zero_mul,add_zero]

#print axioms agrees_ok
end SP03.SymAffine.High.Dense
end
