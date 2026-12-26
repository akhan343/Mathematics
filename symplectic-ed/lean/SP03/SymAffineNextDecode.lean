module
public import SP03.SymAffineNextPacked

/-! Decoding the simultaneous quartic solves. The length bound on
each sparse multiplier prevents carries in all six possible factorizations. -/
@[expose] public section
namespace SP03.SymAffine.Next
open SymHidden
set_option maxHeartbeats 3000000
set_option maxRecDepth 30000

private theorem mask_pack (c : ℕ) : mask c = pack count (fun _ => c) := by
  have one : mask 1 = pack count (fun _ => 1) := by decide +kernel
  have v (n : ℕ) : pack n (fun _ => 1) * c = pack n (fun _ => c) := by
    induction n with
    | zero => simp [pack]
    | succ n ih => rw [pack,pack,add_mul,one_mul,mul_assoc,ih]
  rw [← v,← one]
  simp [mask]

private theorem masked {c w n : ℕ} (hc : c < SymHidden.base)
    (h : w &&& pack n (fun _ => c) = w) :
    w = pack n (digit w) ∧ ∀ j < n, digit w j ≤ c := by
  induction n generalizing w with
  | zero =>
    simp only [pack,Nat.and_zero] at h
    exact ⟨h.symm,by omega⟩
  | succ n ih =>
    rw [pack] at h
    have s := congrArg (fun m : ℕ => m >>> 28) h
    rw [Nat.shiftRight_and_distrib,
      show (c + SymHidden.base * pack n (fun _ => c)) >>> 28 = pack n (fun _ => c) by
        rw [Nat.shiftRight_eq_div_pow,Nat.add_mul_div_left _ _ (by decide : 0<SymHidden.base),
          Nat.div_eq_of_lt hc,zero_add]] at s
    obtain ⟨a,b⟩ := ih s
    constructor
    · rw [pack,funext (digit_next w),← a]
      change w = w%SymHidden.base + SymHidden.base*(w >>> 28)
      rw [Nat.shiftRight_eq_div_pow]
      exact (Nat.mod_add_div _ _).symm
    · intro j hj
      cases j with
      | zero =>
        have t := congrArg (fun m => m % SymHidden.base) h
        rw [Nat.and_mod_two_pow,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hc] at t
        change w % SymHidden.base ≤ c
        rw [← t]
        exact Nat.and_le_right
      | succ j => rw [digit_next]; exact b _ (by omega)

theorem valid_ok {c w : ℕ} (h : valid c w = true) (hc : c < SymHidden.base) :
    w = pack count (digit w) ∧ ∀ j < count, digit w j ≤ c :=
  masked hc (by rw [← mask_pack]; exact beq_iff_eq.mp h)

private theorem kronecker (n i : ℕ) :
    (if i<n then 1 <<< (28*i) else 0) = pack n (fun j => if i=j then 1 else 0) := by
  have zero (k : ℕ) : pack k (fun _ => 0) = 0 := by
    induction k with
    | zero => rfl
    | succ k ih => rw [pack,ih]; simp
  induction n generalizing i with
  | zero => simp [pack]
  | succ n ih =>
    cases i with
    | zero => simp [pack,zero]
    | succ i =>
      rw [pack]
      simp only [Nat.succ_ne_zero,ite_false,zero_add,Nat.succ.injEq, Nat.succ_lt_succ_iff]
      rw [← ih]
      split
      · rw [Nat.shiftLeft_eq,Nat.shiftLeft_eq,Nat.mul_succ,pow_add,one_mul,one_mul,mul_comm]
      · exact (mul_zero _).symm

theorem residual_ok {i : ℕ} {f : ℕ → ℕ}
    (h : residual i (pack count f) = true) (lim : ∀ j < count, f j < SymHidden.base)
    (a : ℕ) (ha : a < count) : (f a : F) = if i=a then 1 else 0 := by
  let q := (pack count f - unitAt i)/1009
  have t : valid 262143 q = true ∧ pack count f = unitAt i + 1009*q := by
    simpa only [residual,Bool.and_eq_true,beq_iff_eq] using h
  obtain ⟨qeq,bd⟩ := valid_ok t.1 (by decide)
  have e := t.2
  rw [qeq,unitAt,kronecker,pack_add] at e
  have inject {n : ℕ} {f g : ℕ → ℕ} (eq : pack n f = pack n g)
      (hf : ∀ i < n, f i < SymHidden.base) (hg : ∀ i < n, g i < SymHidden.base)
      (a : ℕ) (ha : a<n) : f a = g a := by
    induction n generalizing a f g with
    | zero => omega
    | succ n ih =>
      rw [pack,pack] at eq
      have h0 := hf 0 (by omega)
      have h1 := hg 0 (by omega)
      change _ + 268435456 * _ = _ + 268435456 * _ at eq
      change _ < 268435456 at h0 h1
      cases a with
      | zero => omega
      | succ a =>
        apply ih (f:=fun i => f (i+1)) (g:=fun i => g (i+1)) _ _ _ a (by omega)
        · omega
        · exact fun i h => hf _ (by omega)
        · exact fun i h => hg _ (by omega)
  have z : (1009 : F) = 0 := by decide
  rw [inject e lim (by
      intro j hj
      specialize bd j hj
      change _ < 268435456
      split <;> omega) a ha,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,z,zero_mul,add_zero]
  split <;> simp

end SP03.SymAffine.Next
