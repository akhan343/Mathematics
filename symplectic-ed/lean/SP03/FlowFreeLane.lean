module
public import SP03.FlowOrbitMatrix

/-! Simultaneous exact computations in 64 lanes with nonnegative integers. -/
@[expose] public section
noncomputable section
namespace SP03.FlowFree
open Matrix PrimeLift Triple.FourSplit.FlowOrbit
set_option maxHeartbeats 2500000

abbrev base : ℕ := 2^232
structure Lane where
  digits : ℕ
  bound : ℕ
instance : Add Lane := ⟨fun a b => ⟨a.digits+b.digits,a.bound+b.bound⟩⟩
instance : Zero Lane := ⟨⟨0,0⟩⟩
instance : SMul ℕ Lane := ⟨fun a b => ⟨a*b.digits,a*b.bound⟩⟩

def pack : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | n+1, f => f 0 + base * pack n (fun i => f (i+1))

def spread : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, x => x % 2^56 + base * spread n (x >>> 56)
def read : ℕ → ℕ → ℕ
  | 0, x => x % 2^56
  | i+1, x => read i (x >>> 56)

def load (x : ℕ) : Lane := ⟨spread 64 x,2^56⟩
def repeatN (x : ℕ) : Lane := ⟨pack 64 (fun _ => x),x⟩
def flag (k x : ℕ) : Lane := ⟨x*base^k,x⟩

def close : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | n+1, a, b, r =>
    decide (a%base ≤ b%base + r) && decide (b%base ≤ a%base + r) &&
    close n (a >>> 232) (b >>> 232) r

def bounded (a b : Lane) (r : ℕ) :=
  decide (a.bound < base) && decide (b.bound < base) && close 64 a.digits b.digits r

/-- A digit at position i, with a simultaneous carry budget for the whole word. -/
def At (i : ℕ) (a : Lane) (x : ℕ) :=
  ∃ f : ℕ → ℕ, a.digits = pack 64 f ∧ (∀ k < 64, f k ≤ a.bound) ∧ f i = x

variable {i x y : ℕ} {a b : Lane}
theorem At.zero (i : ℕ) : At i 0 0 := by
  refine ⟨fun _ => 0,?_,fun _ _ => Nat.zero_le _,rfl⟩
  have z (n : ℕ) : pack n (fun _ => 0) = 0 := by
    induction n with
    | zero => rfl
    | succ n h => rw [pack,h]; simp
  exact (z 64).symm

theorem At.add (h : At i a x) (g : At i b y) : At i (a+b) (x+y) := by
  obtain ⟨p,u,v,rfl⟩ := h
  obtain ⟨q,w,z,rfl⟩ := g
  refine ⟨fun j => p j + q j,?_,fun j k => Nat.add_le_add (v j k) (z j k),rfl⟩
  change a.digits + b.digits = _
  rw [u,w]
  suffices ∀ n (p q : ℕ → ℕ), pack n p + pack n q = pack n (fun j => p j + q j) from this _ p q
  intro n
  induction n with
  | zero => intros; rfl
  | succ n h =>
    intro p q
    simp only [pack]
    rw [add_add_add_comm,← Nat.mul_add,h]

theorem At.mul (u : ℕ) (h : At i a x) : At i (u • a) (u*x) := by
  obtain ⟨p,v,w,rfl⟩ := h
  refine ⟨fun j => u*p j,?_,fun j k => Nat.mul_le_mul_left _ (w j k),rfl⟩
  change u * a.digits = _
  rw [v]
  suffices ∀ n (p : ℕ → ℕ), u*pack n p = pack n (fun j => u*p j) from this _ p
  intro n
  induction n with
  | zero => intros; simp [pack]
  | succ n h =>
    intro p
    simp only [pack]
    rw [Nat.mul_add,mul_left_comm u base,h]

theorem read_le (i x : ℕ) : read i x < 2^56 := by
  induction i generalizing x with
  | zero => exact Nat.mod_lt _ (by decide)
  | succ n h => exact h _

theorem At.load (i x : ℕ) : At i (FlowFree.load x) (read i x) := by
  refine ⟨fun k => read k x,?_,fun k _ => (read_le k x).le,rfl⟩
  suffices ∀ n x, spread n x = pack n (fun k => read k x) from this _ x
  intro n
  induction n with
  | zero => intros; rfl
  | succ n h => intro x; rw [spread,h,pack]; rfl

theorem At.repeatN (i x : ℕ) : At i (FlowFree.repeatN x) x :=
  ⟨fun _ => x,rfl,fun _ _ => le_rfl,rfl⟩

theorem At.flag {k : ℕ} (h : k < 64) (i x : ℕ) :
    At i (FlowFree.flag k x) (if i=k then x else 0) := by
  refine ⟨fun j => if j=k then x else 0,?_,fun j _ => by simp [FlowFree.flag]; split <;> simp,rfl⟩
  suffices ∀ n k, k < n → x*base^k = pack n (fun j => if j=k then x else 0) from this _ _ h
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    intro k v
    cases k with
    | zero =>
      have z (t : ℕ) : pack t (fun _ => 0) = 0 := by
        induction t with
        | zero => rfl
        | succ t y => rw [pack,y]; simp
      rw [pack]; simp [z]
    | succ k =>
      rw [pack,pow_succ,← mul_assoc,ih k (by omega)]
      simp [mul_comm]

theorem close_sound {n : ℕ} {p q : ℕ → ℕ} {r : ℕ} (u : ∀ j < n, p j < base)
    (v : ∀ j < n, q j < base) (h : close n (pack n p) (pack n q) r)
    (l : i < n) : p i ≤ q i + r ∧ q i ≤ p i + r := by
  induction n generalizing i p q with
  | zero => omega
  | succ n ih =>
    simp only [close,pack] at h
    have a := u 0 (Nat.succ_pos n)
    have b := v 0 (Nat.succ_pos n)
    simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt a,Nat.mod_eq_of_lt b,
      Nat.shiftRight_eq_div_pow,← show base=2^232 from rfl,Nat.add_mul_div_left _ _ (by decide : 0<base),
      Nat.div_eq_of_lt a,Nat.div_eq_of_lt b,zero_add,Bool.and_eq_true,decide_eq_true_eq] at h
    cases i with
    | zero => exact h.1
    | succ i =>
      exact ih (p:=fun j => p (j+1)) (q:=fun j => q (j+1))
        (fun j k => u _ (by omega)) (fun j k => v _ (by omega)) h.2 (by omega)

theorem At.small (h : At i a x) (g : At i b y) {r : ℕ} (z : bounded a b r) (l : i<64) :
    |(x:ℝ)-y| ≤ r := by
  obtain ⟨p,u,v,rfl⟩ := h
  obtain ⟨q,w,t,rfl⟩ := g
  rw [bounded,u,w,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq] at z
  obtain ⟨j,k⟩ := close_sound (fun n e => (v n e).trans_lt z.1.1)
    (fun n e => (t n e).trans_lt z.1.2) z.2 l
  have e : (p i:ℝ) ≤ q i + (r:ℝ) := by exact_mod_cast j
  have f : (q i:ℝ) ≤ p i + (r:ℝ) := by exact_mod_cast k
  rw [abs_le]; constructor <;> linarith

end SP03.FlowFree
end
