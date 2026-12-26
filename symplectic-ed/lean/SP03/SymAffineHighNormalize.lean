module
public import SP03.SymAffineHighDense

/-! Parallel modular reduction of every lane. Replacing each group of
1024 units by 15 preserves the residue modulo 1009. Five such passes
leave at most one subtraction in any lane. -/
@[expose] public section
namespace SP03.SymAffine.High.Dense
open SymHidden (F)
set_option maxHeartbeats 1200000

def extract (n t b w : ℕ) := (w >>> t) &&& mask n (2^b-1)
def fold10 (n w : ℕ) := extract n 0 10 w + 15*extract n 10 24 w
def down (n w : ℕ) := fold10 n (fold10 n (fold10 n (fold10 n (fold10 n w))))
def norm (n w : ℕ) :=
  let v := down n w
  v - 1009*extract n 10 1 (v + mask n 15)

def step (x : ℕ) := x%1024 + 15*(x/1024)
def small (x : ℕ) := step (step (step (step (step x))))

theorem pack_eq {n : ℕ} {f g : ℕ → ℕ} (h : ∀ i<n, f i = g i) : pack n f = pack n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [pack,pack,h 0 (by omega),ih (f:=fun j => f (j+1)) (g:=fun j => g (j+1))
      (fun i hi => h (i+1) (by omega))]

theorem lane_and (a b i : ℕ) : lane (a &&& b) i = lane a i &&& lane b i := by
  rw [lane,lane,lane,Nat.shiftRight_and_distrib,Nat.and_mod_two_pow]

theorem extract_ok {n t b : ℕ} (h : t+b ≤ 34) (w : ℕ) :
    extract n t b w = pack n (fun i => (lane w i / 2^t) % 2^b) := by
  have hpow : 2^b ≤ base := Nat.pow_le_pow_right (by decide) (show b ≤ 34 by omega)
  have hc : 2^b-1 < base := by
    have hb : 0<base := by decide
    omega
  have v : valid n (2^b-1) (extract n t b w) = true := by
    simp [valid,extract,Nat.and_assoc]
  apply (valid_ok v hc).1.trans
  apply pack_eq
  intro i hi
  have m : lane (mask n (2^b-1)) i = 2^b-1 := by
    rw [mask_pack,lane_pack (f:=fun _ => 2^b-1) (fun _ _ => hc) hi]
  rw [extract,lane_and,m,Nat.and_two_pow_sub_one_eq_mod,← Nat.shiftRight_eq_div_pow]
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [lane,base,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]
  rw [show t+(34*i+j) = 34*i+(t+j) by omega]
  by_cases z : j<b
  · simp [z,show j<34 by omega,show t+j<34 by omega]
  simp [z]

theorem fold_ok {n : ℕ} {f : ℕ → ℕ} (h : ∀ i<n, f i < base) :
    fold10 n (pack n f) = pack n (fun i => step (f i)) := by
  rw [fold10,extract_ok (by decide : 0+10≤34),extract_ok (by decide : 10+24≤34),pack_add]
  apply pack_eq
  intro i hi
  rw [lane_pack h hi]
  have b : f i / 2^10 < 2^24 := by
    have t := h i hi
    change _ < 17179869184 at t
    omega
  rw [Nat.mod_eq_of_lt b,pow_zero,Nat.div_one]
  rfl

theorem step_bound {a : ℕ} (h : a < base) : step a < base := by
  change a < 17179869184 at h
  change a%1024 + 15*(a/1024) < 17179869184
  omega

theorem scale (n : ℕ) {f : ℕ → ℕ} (h : ∀ i<n, f i < base) :
    ∀ i<n, step (f i) < base := fun i hi => step_bound (h i hi)

theorem down_ok {n : ℕ} {f : ℕ → ℕ} (h : ∀ i<n, f i < base) :
    down n (pack n f) = pack n (fun i => small (f i)) := by
  have a := scale n h
  have b := scale n a
  have c := scale n b
  have d := scale n c
  rw [down,fold_ok h,fold_ok a,fold_ok b,fold_ok c,fold_ok d]
  rfl

theorem small_bound {x : ℕ} (h : x < base) : small x ≤ 1038 := by
  change x < 17179869184 at h
  unfold small step
  omega

theorem small_mod (x : ℕ) : small x % 1009 = x % 1009 := by
  have t (a : ℕ) : step a % 1009 = a % 1009 := by
    have e : a = step a + 1009*(a/1024) := by unfold step; omega
    exact (Nat.add_mul_mod_self_left _ _ _).symm.trans (congrArg (fun j => j%1009) e).symm
  unfold small
  simp only [t]

theorem norm_ok {n : ℕ} {f : ℕ → ℕ} (h : ∀ i<n, f i < base) :
    norm n (pack n f) = pack n (fun j => f j%1009) := by
  have add : pack n (fun i => small (f i)) + mask n 15 =
      pack n (fun i => small (f i) + 15) := by
    rw [mask_pack]
    simpa only [one_mul] using pack_add n 1 (fun i => small (f i)) (fun _ => 15)
  have b (i : ℕ) (hi : i<n) : small (f i) + 15 < base := by
    have e := small_bound (h i hi)
    change _ < 17179869184
    omega
  simp only [norm,down_ok h,add,extract_ok (by decide : 10+1≤34)]
  apply Nat.sub_eq_of_eq_add
  rw [pack_add]
  apply pack_eq
  intro i hi
  rw [lane_pack b hi,← small_mod (f i)]
  have t := small_bound (h i hi)
  rw [show 2^10 = (1024:ℕ) from rfl,show 2^1 = (2:ℕ) from rfl]
  by_cases z : small (f i) < 1009
  · rw [Nat.div_eq_of_lt (by omega : small (f i)+15<1024),Nat.mod_eq_of_lt z]
    simp
  rw [show (small (f i)+15)/1024 = 1 by omega]
  omega

#print axioms norm_ok
end SP03.SymAffine.High.Dense
end
