module
public import SP03.SymPowerRoute
public import SP03.SymBoundaryProduct

/-! Check 1192 columns at once. Each product has at most 29
ten-bit factors on each side, plus the contribution of the trace.
The test uses an exact integer division by 1009. -/
@[expose] public section
namespace SP03.SymPower
open SymHidden
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

theorem geom (n : ℕ) :
    (1 <<< (28*n)) = 1 + (base-1)*pack n (fun _ => 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 28*(n+1)=28*n+28 by omega,Nat.shiftLeft_add,Nat.shiftLeft_eq,ih,pack]
    change (1+(base-1)*pack n (fun _ => 1))*base =
      1 + (base-1)*(1+base*pack n (fun _ => 1))
    generalize pack n (fun _ => 1) = u
    unfold base
    omega

theorem rep_eq (c : ℕ) : rep c = pack lanes (fun _ => c) := by
  rw [rep,geom,Nat.add_sub_cancel_left,Nat.mul_div_cancel_left _ (by decide : 0 < base-1)]
  generalize lanes = n
  induction n with
  | zero => simp [pack]
  | succ n ih => rw [pack,pack,add_mul,one_mul,mul_assoc,ih]

theorem masked {x c : ℕ} (h : (x &&& rep c) = x) (hc : c < base) (j : ℕ) (hj : j < lanes) :
    digit x j ≤ c := by
  calc
    digit x j = digit (x &&& rep c) j := congrArg (fun w => digit w j) h.symm
    _ = digit x j &&& digit (rep c) j := by
      rw [digit,Nat.shiftRight_and_distrib,Nat.and_mod_two_pow]
      rfl
    _ ≤ digit (rep c) j := Nat.and_le_right
    _ = c := by rw [rep_eq,SymBoundary.digit_pack (fun _ _ => hc) hj]

theorem small_ok {x : ℕ} (h : small x = true) : ∀ j < lanes, digit x j ≤ 1024 :=
  fun j hj => (masked (beq_iff_eq.mp h) (by decide) j hj).trans (by decide)

theorem add_mul {x y c : ℕ} (h : ∀ i < lanes, digit x i + c*digit y i < base) :
    ∀ j < lanes, digit (x+c*y) j = digit x j + c*digit y j := by
  have split (u v : ℕ) :
      u + c*v = digit u 0 + c*digit v 0 + base*(u >>> 28 + c*(v >>> 28)) := by
    change u + c*v = u%base + c*(v%base) + base*(u >>> 28 + c*(v >>> 28))
    rw [Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow,Nat.mul_add base,
      add_add_add_comm,mul_left_comm base c,← Nat.mul_add c,Nat.mod_add_div,Nat.mod_add_div]
  intro j hj
  generalize lanes = n at h hj
  induction j generalizing x y n with
  | zero =>
    change (x+c*y)%base = _
    rw [split,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (h 0 hj)]
  | succ j ih =>
    rw [digit_next,split,Nat.shiftRight_eq_div_pow,
      Nat.add_mul_div_left _ _ (by decide : 0 < base),Nat.div_eq_of_lt (h 0 (by omega)),
      zero_add,digit_next,digit_next]
    rw [Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow]
    apply ih (n:=n-1) _ (by omega)
    intro i hi
    have e := h (i+1) (by omega)
    rw [digit_next,digit_next,Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow] at e
    exact e

theorem zero_ok {x : ℕ} (h : zeroTest x = true) (j : ℕ) (hj : j < lanes) :
    (digit x j : F) = 0 := by
  simp only [zeroTest,Bool.and_eq_true,beq_iff_eq] at h
  have b := masked h.1 (by decide)
  have e := add_mul (x:=0) (c:=1009) (y:=x/1009) (by
    intro i hi
    have := b i hi
    rw [show digit 0 i = 0 by simp [digit]]
    unfold base
    omega) j hj
  rw [zero_add,← h.2] at e
  rw [e,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,show (1009 : F) = 0 by decide,zero_mul]
  simp [digit]

theorem total_digit {n B : ℕ} (f : ℕ → ℕ) (small : n*B < base)
    (b : ∀ i < n, ∀ j < lanes, digit (f i) j ≤ B) (j : ℕ) (hj : j < lanes) :
    digit (total f n) j = ∑ i : Fin n, digit (f i.val) j ∧ digit (total f n) j ≤ n*B := by
  induction n generalizing j with
  | zero => simp [total,digit]
  | succ n ih =>
    rw [Nat.succ_mul] at small ⊢
    have z := ih (by omega) (fun i hi => b _ (by omega))
    have a := add_mul (x:=total f n) (y:=f n) (c:=1) (fun i hi => by
      rw [one_mul]; exact (Nat.add_le_add (z i hi).2 (b n (by omega) i hi)).trans_lt small) j hj
    rw [one_mul,one_mul] at a
    rw [total,a,Fin.sum_univ_castSucc]
    exact ⟨congrArg (· + _) (z j hj).1, Nat.add_le_add (z j hj).2 (b n (by omega) j hj)⟩

namespace Data
variable {d : Data} {t : Chart}

theorem comb_ok {a w n : ℕ} (hn : n ≤ 29)
    (h : ∀ r < n, small (Bank.fetch d.weights (a+r)) = true) (j : ℕ) (hj : j < lanes) :
    digit (d.comb a w n) j =
      ∑ r : Fin n, read w r.val * digit (Bank.fetch d.weights (a+r.val)) j ∧
    digit (d.comb a w n) j ≤ n*(1024*1024) := by
  induction n generalizing j with
  | zero => simp [comb,digit]
  | succ n ih =>
    have z := ih (by omega) (fun r hr => h _ (by omega))
    have b (i : ℕ) (hi : i < lanes) :
        read w n * digit (Bank.fetch d.weights (a+n)) i ≤ 1024*1024 :=
      Nat.mul_le_mul (Nat.mod_lt _ (by decide : 0<1024)).le
        (small_ok (h n (by omega)) i hi)
    rw [comb,add_mul (fun i hi => by
      have := (z i hi).2
      have := b i hi
      unfold base
      omega) j hj,Fin.sum_univ_castSucc,Nat.succ_mul]
    exact ⟨congrArg (· + _) (z j hj).1,Nat.add_le_add (z j hj).2 (b j hj)⟩
end Data
#print axioms zero_ok
end SP03.SymPower
end
