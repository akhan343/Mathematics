import KE01.PowerApplyBoost
import KE01.FastInverse

/-! # Recovering bounded integer coefficients after one packed linear action

We use exact real scalars. A slot counts one addition, subtraction,
multiplication, or comparison. The only fraction used as a primitive constant
is one half. We build the radix by doubling. There is no floor, truncation,
bit extraction or real-to-integer conversion instruction in the kernels.
-/
noncomputable section
open Matrix Finset
namespace KE01.Radix
open Stack (Rect)
variable {P k n m d : ℕ}

def bound (P : ℕ) : ℝ := 2^P

theorem bound_one (P : ℕ) : 1 ≤ bound P := one_le_pow₀ (by norm_num)
theorem bound_pos (P : ℕ) : 0 < bound P := zero_lt_one.trans_le (bound_one _)

/-- Start with 1 and double exactly P times. -/
def doubling : ℕ → Work ℝ
  | 0 => ⟨1,0⟩
  | p+1 =>
    let a := doubling p
    ⟨a.val + a.val,a.ops+1⟩

theorem doubling_spec (P : ℕ) : (doubling P).val = bound P ∧ (doubling P).ops = P := by
  induction P with
  | zero => simp [doubling,bound]
  | succ p ih =>
    simp only [doubling,ih.1,ih.2,bound,pow_succ,mul_two,and_self]

/-- Recover the integer part in [0,2^d) by d comparisons. At each
level t is halved, and at most one subtraction and addition are used. -/
def splitBits : ℕ → ℝ → ℝ → Work ℝ
  | 0, _, _ => ⟨0,0⟩
  | d+1,t,x =>
    let h := t * (1/2)
    if h ≤ x then
      let y := splitBits d h (x-h)
      ⟨h + y.val, y.ops + 4⟩
    else
      let y := splitBits d h x
      ⟨y.val, y.ops + 2⟩

theorem splitBits_ops (d : ℕ) (t x : ℝ) : (splitBits d t x).ops ≤ 4*d := by
  induction d generalizing t x with
  | zero => simp [splitBits]
  | succ d ih =>
    rw [splitBits]
    dsimp only
    split
    · exact (Nat.add_le_add_right (ih _ _) 4).trans_eq (by ring)
    · exact (Nat.add_le_add_right (ih _ _) 2).trans (by omega)

theorem splitBits_spec {x : ℝ} (hx : 0 ≤ x) (hu : x < bound d) :
    ∃ z : ℤ, (splitBits d (bound d) x).val = z ∧ (z:ℝ) ≤ x ∧ x < (z:ℝ)+1 := by
  induction d generalizing x with
  | zero =>
    exact ⟨0,by simp [splitBits],by simpa,by simpa [bound] using hu⟩
  | succ d ih =>
    have ht : bound (d+1) = 2*bound d := pow_succ' _ _
    have hh : bound (d+1)*(1/2) = bound d := by rw [ht]; ring
    rw [splitBits]
    dsimp only
    rw [hh]
    split
    next h =>
      obtain ⟨z,he,hl,hr⟩ := ih (x := x-bound d) (sub_nonneg.mpr h) (by linarith)
      refine ⟨(2^d:ℤ)+z,?_,?_,?_⟩
      · dsimp only
        rw [he]
        simp [bound]
      · push_cast
        unfold bound at hl
        linarith
      · push_cast
        unfold bound at hr
        linarith
    next h => exact ih hx (lt_of_not_ge h)

/-- Signed extraction, with both endpoints ±2^P admissible. -/
def digit (P : ℕ) (M x : ℝ) : Work ℝ :=
  let y := splitBits (P+2) (4*M) (x + M + 1/2)
  ⟨y.val - M, y.ops+4⟩

theorem digit_ops (P : ℕ) (M x : ℝ) : (digit P M x).ops ≤ 4*P+12 := by
  unfold digit
  dsimp only
  exact (Nat.add_le_add_right (splitBits_ops _ _ _) 4).trans_eq (by ring)

/-- A signed rounding routine. The proof also applies to a leading
digit perturbed by the less significant digits. -/
theorem digit_round {x : ℝ} (hx : |x| ≤ bound P + 1/3) :
    ∃ z : ℤ, (digit P (bound P) x).val = z ∧ |(z:ℝ)-x| ≤ 1/2 := by
  have hb : bound (P+2) = 4*bound P := by unfold bound; rw [pow_add]; ring
  obtain ⟨hl,hr⟩ := abs_le.mp hx
  have hm := bound_one P
  obtain ⟨z,he,ha,hb'⟩ := splitBits_spec (d := P+2) (x := x + bound P + 1/2)
    (by linarith) (by linarith)
  have hz : ((z - 2^P : ℤ):ℝ) = z - bound P := by simp [bound]
  refine ⟨z - 2^P,?_,?_⟩
  · unfold digit
    dsimp only
    rw [← hb, he, hz]
  · rw [hz,abs_le]
    constructor <;> linarith

theorem digit_spec {z : ℤ} {x : ℝ} (hz : |(z:ℝ)| ≤ bound P)
    (hx : |x-(z:ℝ)| ≤ 1/3) : (digit P (bound P) x).val = z := by
  have ht : |x| ≤ bound P + 1/3 := by
    calc
      _ = |(z:ℝ) + (x-z)| := by rw [add_sub_cancel]
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add hz hx)
  obtain ⟨b,he,hb⟩ := digit_round ht
  obtain ⟨hb₁,hb₂⟩ := abs_le.mp hb
  obtain ⟨hx₁,hx₂⟩ := abs_le.mp hx
  have h₁ : b < z+1 := by exact_mod_cast (show (b:ℝ) < z+1 by linarith)
  have h₂ : z < b+1 := by exact_mod_cast (show (z:ℝ) < b+1 by linarith)
  rwa [show b = z by omega] at he

def base (P : ℕ) := 4*bound P

theorem base_pos (P : ℕ) : 0 < base P := mul_pos (by norm_num) (bound_pos _)

def powers (P : ℕ) : Vec k := fun i => (base P)⁻¹ ^ i.val

/-- The most significant coefficient has unit weight. -/
def packed (P : ℕ) (v : Vec k) : ℝ := v ⬝ᵥ powers P

theorem packed_zero (P : ℕ) (v : Vec 0) : packed P v = 0 := by
  simp [packed,dotProduct]

theorem packed_succ (P : ℕ) (v : Vec (k+1)) :
    packed P v = v 0 + (base P)⁻¹ * packed P (Fin.tail v) := by
  simp only [packed,dotProduct,powers,Fin.sum_univ_succ,Fin.val_zero,pow_zero,mul_one,
    Fin.val_succ,pow_succ,Finset.mul_sum]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [Fin.tail_def]
  ring

theorem fraction_small {v : Vec k} (h : ∀ i, |v i| ≤ bound P) :
    |(base P)⁻¹ * packed P v| ≤ 1/3 := by
  induction k with
  | zero => rw [packed_zero,mul_zero,abs_zero]; norm_num
  | succ k ih =>
    have ht := ih (v := Fin.tail v) (fun i => h i.succ)
    rw [abs_mul,abs_of_pos (inv_pos.mpr (base_pos P)),inv_mul_le_iff₀ (base_pos P)]
    rw [packed_succ]
    refine (abs_add_le _ _).trans ((add_le_add (h 0) ht).trans ?_)
    unfold base
    linarith [bound_one P]

/-- Lattice membership is a specification only. The algorithm returns
the coefficients as real field elements. -/
def Fits (P : ℕ) (x : ℝ) := (∃ z : ℤ, x = z) ∧ |x| ≤ bound P

/-- M is the precomputed 2^P. The last remainder is computed too. -/
def decode (P : ℕ) (M : ℝ) : (k : ℕ) → ℝ → Work (Vec k)
  | 0,_ => ⟨0,0⟩
  | k+1,x =>
    let y := digit P M x
    let z := decode P M k ((4*M)*(x-y.val))
    ⟨Fin.cons y.val z.val, y.ops + z.ops + 3⟩

theorem decode_ops (P : ℕ) (M : ℝ) (k : ℕ) (x : ℝ) :
    (decode P M k x).ops ≤ k*(4*P+15) := by
  induction k generalizing x with
  | zero => simp [decode]
  | succ k ih =>
    rw [decode]
    dsimp only
    exact (Nat.add_le_add_right (Nat.add_le_add (digit_ops _ _ _) (ih _)) 3).trans_eq (by ring)

theorem decode_packed {v : Vec k} (h : ∀ i, Fits P (v i)) :
    (decode P (bound P) k (packed P v)).val = v := by
  induction k with
  | zero => exact Subsingleton.elim _ _
  | succ k ih =>
    have ht := fraction_small (P := P) (v := Fin.tail v) (fun i => (h i.succ).2)
    have he : (digit P (bound P) (packed P v)).val = v 0 := by
      obtain ⟨⟨z,hz⟩,hu⟩ := h 0
      rw [hz] at hu ⊢
      refine digit_spec hu ?_
      rw [packed_succ,hz,add_sub_cancel_left]
      exact ht
    have hr : 4*bound P*(packed P v - v 0) = packed P (Fin.tail v) := by
      rw [packed_succ,add_sub_cancel_left]
      exact mul_inv_cancel_left₀ (base_pos _).ne' _
    rw [decode]
    dsimp only
    rw [he,hr,ih (v := Fin.tail v) (fun i => h i.succ),Fin.cons_self_tail]

theorem integer_decode (P : ℕ) (v : Fin k → ℤ) (h : ∀ i, |v i| ≤ 2^P) :
    let x := packed P (fun i => (v i:ℝ))
    let y := decode P (doubling P).val k x
    y.val = (fun i => (v i:ℝ)) ∧ (doubling P).ops + y.ops ≤ P + k*(4*P+15) := by
  dsimp only
  rw [(doubling_spec P).1,(doubling_spec P).2]
  refine ⟨decode_packed (fun i => ⟨⟨v i,rfl⟩,?_⟩),Nat.add_le_add_left (decode_ops _ _ _ _) _⟩
  unfold bound
  exact_mod_cast h i

def halving : ℕ → Work ℝ
  | 0 => ⟨1,0⟩
  | p+1 =>
    let a := halving p
    ⟨a.val * (1/2),a.ops+1⟩

theorem halving_spec (P : ℕ) :
    (halving P).val = (bound P)⁻¹ ∧ (halving P).ops = P := by
  induction P with
  | zero => simp [halving,bound]
  | succ p ih => simp [halving,ih.1,ih.2,bound,pow_succ,one_div,mul_comm]

theorem inverse_base (P : ℕ) : (halving (P+2)).val = (base P)⁻¹ := by
  rw [(halving_spec _).1,base,bound,bound,pow_add]
  ring_nf

/-- Horner evaluation from the least significant end. -/
def horner (q : ℝ) : {k : ℕ} → Vec k → Work ℝ
  | 0,_ => ⟨0,0⟩
  | k+1,v =>
    let r := horner (k:=k) q (Fin.tail v)
    ⟨v 0 + q*r.val,r.ops+2⟩

theorem horner_val (P : ℕ) (v : Vec k) :
    (horner (base P)⁻¹ v).val = packed P v := by
  induction k with
  | zero => rw [packed_zero,horner]
  | succ k ih =>
    rw [horner,packed_succ]
    dsimp only
    rw [ih]

theorem horner_ops (q : ℝ) (v : Vec k) : (horner q v).ops = 2*k := by
  induction k with
  | zero => simp [horner]
  | succ k ih => simp [horner,ih,mul_add]

def rows (P : ℕ) (X : Rect n k) : Work (Vec n) :=
  let h := halving (P+2)
  let z := fun i => horner h.val (X i)
  ⟨fun i => (z i).val,h.ops + ∑ i, (z i).ops⟩

theorem rows_val (P : ℕ) (X : Rect n k) :
    (rows P X).val = X *ᵥ powers P := by
  funext i
  simp only [rows,inverse_base,horner_val]
  rfl

theorem rows_ops (P : ℕ) (X : Rect n k) :
    (rows P X).ops = P + 2 + 2*n*k := by
  simp only [rows,horner_ops,(halving_spec _).2,sum_const,card_univ,
    Fintype.card_fin,smul_eq_mul]
  ring

/-- Arbitrary real matrix action. The linearity identity itself needs
no integrality or size assumption. -/
theorem packed_mul (P : ℕ) (A : Rect m n) (X : Rect n k) :
    A *ᵥ (rows P X).val = (rows P (A * X)).val := by
  rw [rows_val,rows_val,mulVec_mulVec]

def unpack (P k : ℕ) (x : Vec m) : Work (Rect m k) :=
  let h := doubling P
  let y := fun i => decode P h.val k (x i)
  ⟨Matrix.of fun i => (y i).val,h.ops + ∑ i, (y i).ops⟩

theorem unpack_ops (P k : ℕ) (x : Vec m) :
    (unpack P k x).ops ≤ P + m*k*(4*P+15) := by
  simp only [unpack,(doubling_spec _).1,(doubling_spec _).2]
  apply Nat.add_le_add_left
  refine (sum_le_sum (fun i (_ : i ∈ (univ : Finset (Fin m))) =>
    decode_ops P (bound P) k (x i))).trans_eq ?_
  simp [mul_assoc]

theorem unpack_rows {X : Rect m k} (h : ∀ i j, Fits P (X i j)) :
    (unpack P k (rows P X).val).val = X := by
  ext i j
  simp only [unpack,(doubling_spec _).1,rows,inverse_base,horner_val,Matrix.of_apply]
  rw [decode_packed (h i)]

def batch (P : ℕ) (A : Rect m n) (X : Rect n k) : Work (Rect m k) :=
  let x := rows P X
  let y := mv A x.val
  let z := unpack P k y.val
  ⟨z.val,x.ops + y.ops + z.ops⟩

theorem batch_spec (P : ℕ) (A : Rect m n) (X : Rect n k)
    (h : ∀ i j, Fits P ((A*X) i j)) :
    (batch P A X).val = A * X ∧
    (batch P A X).ops ≤ P+2+2*n*k + 2*nnz A + (P + m*k*(4*P+15)) := by
  simp only [batch,mv_val,mv_ops,rows_ops,packed_mul]
  exact ⟨unpack_rows h,Nat.add_le_add_left (unpack_ops _ _ _) _⟩

/-- Store one packed scalar per column, then take a single dot product. -/
def apply (P m : ℕ) (w x : Vec n) : Work (Vec m) :=
  let h := doubling P
  let y := decode P h.val m (w ⬝ᵥ x)
  ⟨y.val,h.ops + 2*n + y.ops⟩

theorem apply_ops (P m : ℕ) (w x : Vec n) :
    (apply P m w x).ops ≤ P + 2*n + m*(4*P+15) := by
  simp only [apply,(doubling_spec _).2]
  exact Nat.add_le_add_left (decode_ops _ _ _ _) _

theorem apply_val (A : Rect m n) (x : Vec n) (h : ∀ i, Fits P ((A *ᵥ x) i)) :
    (apply P m (rows P Aᵀ).val x).val = A *ᵥ x := by
  have he : (rows P Aᵀ).val ⬝ᵥ x = packed P (A *ᵥ x) := by
    rw [rows_val, dotProduct_comm, dotProduct_transpose_mulVec,dotProduct_comm]
    rfl
  simp only [apply,(doubling_spec _).1,he]
  exact decode_packed h

/-- Bound the absolute value of the sum by a uniform term bound. -/
theorem sum_abs {v : Vec n} {a : ℝ} (h : ∀ i, |v i| ≤ a) :
    |∑ i, v i| ≤ n*a := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (s := univ) (fun i _ => h i)).trans_eq ?_)
  simp

theorem bound_add (d e : ℕ) : bound (d+e) = bound d * bound e := pow_add _ _ _

theorem Fits.dot {a b D : ℕ} {x y : Vec n} (h : ∀ i, Fits a (x i))
    (g : ∀ i, Fits b (y i)) (hn : n ≤ 2^D) :
    Fits (D+(a+b)) (x ⬝ᵥ y) := by
  constructor
  · choose u hu using fun i => (h i).1
    choose v hv using fun i => (g i).1
    refine ⟨∑ i, u i * v i,?_⟩
    simp only [dotProduct,Int.cast_sum,Int.cast_mul,hu,hv]
  · rw [bound_add,bound_add]
    have hn' : (n:ℝ) ≤ bound D := by unfold bound; exact_mod_cast hn
    refine (sum_abs (v := fun i => x i*y i) (a := bound a*bound b) ?_).trans ?_
    · intro i
      rw [abs_mul]
      exact mul_le_mul (h i).2 (g i).2 (abs_nonneg _) (bound_pos _).le
    · exact mul_le_mul_of_nonneg_right hn' (mul_pos (bound_pos _) (bound_pos _)).le

theorem Fits.mulVec {a b D : ℕ} {A : Rect m n} {x : Vec n}
    (h : ∀ i j, Fits a (A i j)) (g : ∀ i, Fits b (x i)) (hn : n ≤ 2^D) (i : Fin m) :
    Fits (D+(a+b)) ((A *ᵥ x) i) := Fits.dot (h i) g hn

theorem Fits.mul {a b D : ℕ} {A : Rect m n} {X : Rect n k}
    (h : ∀ i j, Fits a (A i j)) (g : ∀ i j, Fits b (X i j)) (hn : n ≤ 2^D)
    (i : Fin m) (j : Fin k) : Fits (D+(a+b)) ((A * X) i j) :=
  Fits.dot (h i) (fun l => g l j) hn

section Quantized
variable {U B D E : ℕ}

/-- U bounds the absolute input by 2^U, B sets the mesh to 2^(-B).
Clip the scaled value before rounding, even on out-of-range inputs.
Both scale factors are charged afresh for each scalar. -/
def quantize (U B : ℕ) (x : ℝ) : Work ℝ :=
  let t := doubling B
  let h := doubling (U+B)
  let y := min h.val (max (-h.val) (t.val*x))
  let c := digit (U+B) h.val y
  ⟨c.val,t.ops+h.ops+4+c.ops⟩

def scalarCost (U B : ℕ) := B + (U+B) + 4 + (4*(U+B)+12)

theorem quantize_ops (U B : ℕ) (x : ℝ) :
    (quantize U B x).ops ≤ scalarCost U B := by
  simp only [quantize,scalarCost,(doubling_spec _).2]
  exact Nat.add_le_add_left (digit_ops _ _ _) _

def fixed (U B : ℕ) (x : ℝ) := (quantize U B x).val

theorem fixed_eq (U B : ℕ) (x : ℝ) :
    fixed U B x =
      (digit (U+B) (bound (U+B)) (min (bound (U+B))
        (max (-bound (U+B)) (bound B * x)))).val := by
  simp only [fixed,quantize,(doubling_spec _).1]

theorem fixed_fits (U B : ℕ) (x : ℝ) :
    Fits (U+B+1) (fixed U B x) := by
  let M := bound (U+B)
  let y := min M (max (-M) (bound B * x))
  have hm : 1 ≤ M := bound_one _
  have hy : |y| ≤ M := abs_le.mpr ⟨le_min (by linarith) (le_max_left _ _),min_le_left _ _⟩
  have h : |y| ≤ bound (U+B)+1/3 := hy.trans (le_add_of_nonneg_right (by norm_num))
  obtain ⟨z,he,hz⟩ := digit_round h
  rw [fixed_eq,he]
  refine ⟨⟨z,rfl⟩,?_⟩
  have hb : bound (U+B+1) = 2*M := pow_succ' _ _
  rw [hb]
  calc
    _ = |(z:ℝ)-y+y| := by rw [sub_add_cancel]
    _ ≤ _ := (abs_add_le _ _).trans ((add_le_add hz hy).trans (by linarith))

theorem fixed_error {x : ℝ} (B : ℕ) (hx : |x| ≤ bound U) :
    |(bound B)⁻¹ * fixed U B x - x| ≤ (bound B)⁻¹ * (1/2) := by
  have ht := bound_pos B
  have hh : |bound B * x| ≤ bound (U+B) := by
    rw [abs_mul,abs_of_pos ht,bound_add,mul_comm (bound U)]
    exact mul_le_mul_of_nonneg_left hx ht.le
  obtain ⟨h₁,h₂⟩ := abs_le.mp hh
  obtain ⟨z,he,hz⟩ := digit_round (hh.trans (le_add_of_nonneg_right (by norm_num)))
  rw [fixed_eq,max_eq_right h₁,min_eq_right h₂,he]
  have h : (bound B)⁻¹*(z:ℝ)-x = (bound B)⁻¹*((z:ℝ)-bound B*x) := by
    rw [mul_sub,inv_mul_cancel_left₀ ht.ne']
  rw [h,abs_mul,abs_of_pos (inv_pos.mpr ht)]
  exact mul_le_mul_of_nonneg_left hz (inv_pos.mpr ht).le

theorem fixed_size (U B : ℕ) (x : ℝ) :
    |(bound B)⁻¹ * fixed U B x| ≤ 2 * bound U := by
  rw [abs_mul,abs_of_pos (inv_pos.mpr (bound_pos _)),inv_mul_le_iff₀ (bound_pos _)]
  have h := (fixed_fits U B x).2
  rw [show bound (U+B+1) = 2*bound (U+B) from pow_succ' _ _,bound_add] at h
  exact h.trans_eq (by ring)

theorem fixed_product {x y : ℝ} (B : ℕ) (hx : |x| ≤ bound U) (hy : |y| ≤ bound U) :
    |(bound B)⁻¹ ^ 2 * (fixed U B x * fixed U B y) - x*y| ≤
      (bound B)⁻¹ * (2*bound U) := by
  let a := (bound B)⁻¹ * fixed U B x
  let b := (bound B)⁻¹ * fixed U B y
  have hv : (bound B)⁻¹ ^ 2 * (fixed U B x * fixed U B y) - x*y =
      (a-x)*b + x*(b-y) := by unfold a b; ring
  rw [hv]
  have ht := inv_pos.mpr (bound_pos B)
  have hu := bound_pos U
  have hn : 0 ≤ (bound B)⁻¹*(1/2) := by positivity
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul (a-x) b, abs_mul x (b-y)]
  refine (add_le_add (mul_le_mul (fixed_error B hx) (fixed_size U B y) (abs_nonneg _) hn)
    (mul_le_mul hx (fixed_error B hy) (abs_nonneg _) hu.le)).trans ?_
  linarith [mul_nonneg ht.le hu.le]

def intMat (U B : ℕ) (A : Rect m n) : Rect m n :=
  Matrix.of fun i j => fixed U B (A i j)

def intVec (U B : ℕ) (x : Vec n) : Vec n := fun i => fixed U B (x i)

/-- The bit bound for one dot product of rounded integers. -/
def width (U B D : ℕ) := D+((U+B+1)+(U+B+1))

/-- Prepare one packed number per column. -/
def setup (U B D : ℕ) (A : Rect m n) : Work (Vec n) :=
  let y := fun i j => quantize U B (A i j)
  let w := rows (width U B D) ((Matrix.of fun i j => (y i j).val)ᵀ)
  ⟨w.val, (∑ i, ∑ j, (y i j).ops) + w.ops⟩

theorem setup_ops (U B D : ℕ) (A : Rect m n) :
    (setup U B D A).ops ≤ m*n*scalarCost U B + (width U B D + 2 + 2*n*m) := by
  simp only [setup,rows_ops]
  apply Nat.add_le_add_right
  refine (sum_le_sum (s:=univ) (fun i _ =>
    sum_le_sum (s:=univ) (fun j _ => quantize_ops U B (A i j)))).trans_eq ?_
  simp [mul_assoc]

/-- Apply the preprocessed matrix once. The dimensional parameters m,
U, B, D and the vector w of n stored scalars are the entire persistent state. -/
def evaluate (U B D m : ℕ) (w x : Vec n) : Work (Vec m) :=
  let z := fun i => quantize U B (x i)
  let y := apply (width U B D) m w (fun i => (z i).val)
  let s := halving B
  ⟨(s.val*s.val) • y.val, (∑ i, (z i).ops) + y.ops + s.ops + 1 + m⟩

theorem evaluate_ops (U B D m : ℕ) (w x : Vec n) :
    (evaluate U B D m w x).ops ≤
      n*scalarCost U B + (width U B D + 2*n + m*(4*width U B D+15)) + B + 1 + m := by
  simp only [evaluate,(halving_spec _).2]
  apply Nat.add_le_add_right
  apply Nat.add_le_add_right
  apply Nat.add_le_add_right
  refine Nat.add_le_add ?_ (apply_ops _ _ _ _)
  refine (sum_le_sum (s:=univ) (fun i _ => quantize_ops U B (x i))).trans_eq ?_
  simp

theorem evaluate_val (U B : ℕ) (hn : n ≤ 2^D) (A : Rect m n) (x : Vec n) :
    (evaluate U B D m (setup U B D A).val x).val =
      ((bound B)⁻¹ ^ 2) • (intMat U B A *ᵥ intVec U B x) := by
  have h : ∀ i, Fits (width U B D) ((intMat U B A *ᵥ intVec U B x) i) :=
    Fits.mulVec (fun i j => fixed_fits U B (A i j)) (fun i => fixed_fits U B (x i)) hn
  change ((halving B).val*(halving B).val) •
    (apply (width U B D) m (rows (width U B D) (intMat U B A)ᵀ).val (intVec U B x)).val = _
  rw [(halving_spec B).1,← sq, apply_val _ _ h]

theorem evaluate_error (B : ℕ) (hn : n ≤ 2^D) {A : Rect m n} {x : Vec n}
    (hA : ∀ i j, |A i j| ≤ bound U) (hx : ∀ i, |x i| ≤ bound U) (i : Fin m) :
    |(evaluate U B D m (setup U B D A).val x).val i - (A *ᵥ x) i| ≤
      n * ((bound B)⁻¹ * (2*bound U)) := by
  rw [evaluate_val U B hn A x]
  simp only [Pi.smul_apply,smul_eq_mul,mulVec,dotProduct,Finset.mul_sum,← sum_sub_distrib]
  exact sum_abs fun j => fixed_product B (hA i j) (hx j)

theorem evaluate_length (hB : U+1+D+D+E ≤ B) (hm : m ≤ 2^D) (hn : n ≤ 2^D)
    {A : Rect m n} {x : Vec n} (hA : ∀ i j, |A i j| ≤ bound U)
    (hx : ∀ i, |x i| ≤ bound U) :
    len2 ((evaluate U B D m (setup U B D A).val x).val - A *ᵥ x) ≤
      ((bound E)⁻¹)^2 := by
  let W := (n:ℝ) * ((bound B)⁻¹ * (2 * bound U))
  have hp := bound_pos U
  have hb := bound_pos B
  have he := bound_pos E
  have hd := bound_pos D
  have hm' : (m:ℝ) ≤ bound D := by unfold bound; exact_mod_cast hm
  have hn' : (n:ℝ) ≤ bound D := by unfold bound; exact_mod_cast hn
  have h : bound D * W ≤ (bound E)⁻¹ := by
    calc
      _ ≤ bound D * (bound D * ((bound B)⁻¹ * (2*bound U))) := by unfold W; gcongr
      _ = (bound B)⁻¹ * bound (U+1+D+D) := by
        rw [bound_add,bound_add,show bound (U+1) = 2*bound U from pow_succ' _ _]
        ring
      _ ≤ _ := by
        rw [inv_mul_le_iff₀ hb,← div_eq_mul_inv, le_div_iff₀ he,← bound_add]
        exact pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hB
  have hs : (m:ℝ) ≤ (bound D)^2 :=
    hm'.trans (by simpa using pow_le_pow_right₀ (bound_one D) (by decide : 1 ≤ 2))
  rw [len2_sum]
  calc
    _ ≤ ∑ _ : Fin m, W^2 := by
      refine sum_le_sum fun i _ => ?_
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (evaluate_error B hn hA hx i) 2
    _ = m*W^2 := by simp
    _ ≤ (bound D * W)^2 := by rw [mul_pow (bound D) W]; exact mul_le_mul_of_nonneg_right hs (sq_nonneg _)
    _ ≤ _ := pow_le_pow_left₀ (by unfold W; positivity) h 2

end Quantized

/-- A fixed format with ample precision for the bounded-operator regime.
The implementation takes no spectral data or accuracy certificate. -/
def prepare (L : ℕ) (A : Rect m n) := setup (120*L^2) (10000*L^2) (2*L) A
def act (L m : ℕ) (w x : Vec n) := evaluate (120*L^2) (10000*L^2) (2*L) m w x

private theorem format_bounds {L : ℕ} (hL : 1 ≤ L) :
    scalarCost (120*L^2) (10000*L^2) ≤ 60616*L^2 ∧
    width (120*L^2) (10000*L^2) (2*L) ≤ 20244*L^2 := by
  have h : L ≤ L^2 := Nat.le_self_pow (by decide) _
  unfold scalarCost width
  omega

theorem prepare_cost {L : ℕ} (hL : 1 ≤ L) (A : Rect m n) :
    (prepare L A).ops ≤ 100000*L^2*(1+m*n) := by
  obtain ⟨hs,hw⟩ := format_bounds hL
  have hp := Nat.le_self_pow (n := 2) (a:=L) (by decide)
  have hh := Nat.mul_le_mul_left (m*n) (hL.trans hp)
  have hi := Nat.mul_le_mul_left (m*n) hs
  refine (setup_ops _ _ _ A).trans ?_
  linarith [Nat.zero_le (m*n)]

theorem act_cost {L : ℕ} (hL : 1 ≤ L) (m : ℕ) (w x : Vec n) :
    (act L m w x).ops ≤ 100000*L^2*(1+n+m) := by
  obtain ⟨hs,hw⟩ := format_bounds hL
  have hp : L ≤ L^2 := Nat.le_self_pow (by decide) _
  have hi := Nat.mul_le_mul_left n hs
  have hj := Nat.mul_le_mul_left m hw
  have ha := Nat.mul_le_mul_left m (hL.trans hp)
  have hb := Nat.mul_le_mul_left n (hL.trans hp)
  refine (evaluate_ops _ _ _ _ w x).trans ?_
  linarith

/-- Per-vector accuracy and worst-case charge of a reusable packed
matrix. The input may vary adaptively, provided its entries stay bounded.
The charge bound is unconditional by act_cost. -/
theorem act_spec {L : ℕ} (hL : 1 ≤ L) (hm : m ≤ 2^(2*L)) (hn : n ≤ 2^(2*L))
    {A : Rect m n} (hA : ∀ i j, |A i j| ≤ 2^(120*L^2)) :
    let w := prepare L A
    w.ops ≤ 100000*L^2*(1+m*n) ∧
    ∀ x : Vec n, (act L m w.val x).ops ≤ 100000*L^2*(1+n+m) ∧
      ((∀ i, |x i| ≤ 2^(120*L^2)) →
        len2 ((act L m w.val x).val - A *ᵥ x) ≤ ((2:ℝ)^(9000*L^2))⁻¹ ^ 2) := by
  refine ⟨prepare_cost hL A,fun x => ⟨act_cost hL m _ x,fun hx => ?_⟩⟩
  have hp : L ≤ L^2 := Nat.le_self_pow (by decide) _
  exact evaluate_length (U:=120*L^2) (B:=10000*L^2) (E:=9000*L^2)
    (by omega) hm hn hA hx

#print axioms act_spec

section Moments
variable {L r j a b z : ℕ}

theorem Fits.mono {x : ℝ} (h : Fits a x) (hab : a ≤ b) : Fits b x :=
  ⟨h.1,h.2.trans (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hab)⟩

theorem fits_one : Fits 0 1 := ⟨⟨1,by simp⟩,by simp [bound]⟩
theorem fits_zero : Fits 0 0 := ⟨⟨0,by simp⟩,by simp [bound]⟩
theorem fits_minus : Fits 0 (-1) := ⟨⟨-1,by simp⟩,by simp [bound]⟩

theorem Fits.gram {A : Mat n} {X : Rect n k} (h : ∀ i j, Fits a (A i j))
    (g : ∀ i j, Fits b (X i j)) (hn : n ≤ 2^L) (z : ℕ) (i : Fin n) (j : Fin k) :
    Fits (b + z*(2*L+2*a)) (((A*Aᵀ)^z * X) i j) := by
  induction z generalizing i j with
  | zero => simpa using g i j
  | succ z ih =>
    rw [pow_succ', Matrix.mul_assoc, Matrix.mul_assoc]
    have ht : ∀ p q, Fits a (Aᵀ p q) := fun p q => h q p
    have hj : ∀ p q, Fits (b + z*(2*L+2*a)) (((A*Aᵀ)^z * X) p q) := by
      intro p q
      exact ih p q
    exact (Fits.mul h (Fits.mul ht hj hn) hn i j).mono (le_of_eq (by ring))

def moment (A : Mat n) (R : Rect n r) (z : ℕ) := Rᵀ * ((A * Aᵀ)^z * R)

theorem moment_size {A : Mat n} {R : Rect n r} (h : ∀ i j, Fits a (A i j))
    (g : ∀ i j, Fits b (R i j)) (hn : n ≤ 2^L) (z : ℕ) (i j : Fin r) :
    Fits (L+(b+(b+z*(2*L+2*a)))) (moment A R z i j) := by
  have ht : ∀ p q, Fits b (Rᵀ p q) := fun p q => g q p
  exact Fits.mul ht (Fits.gram h g hn z) hn i j

namespace Walsh
open FastEmbed TracePower

theorem extension (h : n ≤ m) (i : Fin m) (j : Fin n) : Fits 0 (extend h i j) := by
  simp only [extend,Matrix.of_apply]
  split
  · exact fits_one
  · exact fits_zero

theorem pick_fit (h : d ≤ 2^L) (w : Bits d) (i : Fin r) (j : Fin d) :
    Fits L (pick r w i j) := by
  unfold pick
  split
  next hw =>
    have hz : ∀ i j, Fits 0 ((pad w)ᵀ i j) := by
      intro p q
      change Fits 0 (if q = (keptRows w).orderEmbOfFin rfl p then 1 else 0)
      split
      · exact fits_one
      · exact fits_zero
    have hh : Stack.selected w ≤ 2^L := (show Stack.selected w ≤ d from
      (card_le_univ _).trans_eq (Fintype.card_fin _)).trans h
    simpa using Fits.mul (extension hw) hz hh i j
  next => exact fits_zero.mono (Nat.zero_le _)

theorem spread_fit (hn : n ≤ 2^L) (w : Bits (order n))
    (i : Fin (order n)) (j : Fin n) : Fits (2*L) (spread n w i j) := by
  have h : ∀ i j, Fits 0 ((walsh (Nat.clog 2 n)).H i j) := by
    intro p q
    rcases sq_eq_one_iff.mp ((walsh (Nat.clog 2 n)).signs p q) with he|he
    · rw [he]; exact fits_one
    · rw [he]; exact fits_minus
  have g : ∀ i j, Fits 0 ((diagonal (Stack.signs w)) i j) := by
    intro p q
    by_cases he : p = q
    · subst q
      rw [diagonal_apply_eq,Stack.signs]
      split
      · exact fits_one
      · exact fits_minus
    · rw [diagonal_apply_ne _ he]
      exact fits_zero
  have hd := order_bound hn
  simpa only [spread,zero_add,add_zero,two_mul] using
    Fits.mul (Fits.mul h g hd) (extension (le_order n)) hd i j

theorem sketch_fit (hn : n ≤ 2^L) (k : ℕ) (w : FastEmbed.Ω n)
    (i : Fin n) (j : Fin (FastEmbed.width n k L)) :
    Fits (4*L) ((PowerApply.sketch n k L w).mat i j) := by
  have h := order_bound hn
  exact (Fits.mul (pick_fit (r:=FastEmbed.width n k L) h w.2) (spread_fit hn w.1)
    h j i).mono (le_of_eq (by ring))

end Walsh

/-- Initialize the one vector of packing weights. -/
def walk (q : ℝ) : (k : ℕ) → ℝ → Work (Vec k)
  | 0,_ => ⟨0,0⟩
  | k+1,a =>
    let w := walk q k (q*a)
    ⟨Fin.cons a w.val,w.ops+1⟩

def geometric (q : ℝ) (k : ℕ) := walk q k 1

theorem walk_val (q : ℝ) (k : ℕ) (a : ℝ) :
    (walk q k a).val = fun i => q^i.val * a := by
  induction k generalizing a with
  | zero => exact Subsingleton.elim _ _
  | succ k ih =>
    funext i
    rw [walk]
    dsimp only
    rw [ih]
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · simp [pow_succ,mul_assoc]

theorem geometric_val (P k : ℕ) :
    (geometric (base P)⁻¹ k).val = powers P := by
  funext i
  simp [geometric,walk_val,powers]

theorem geometric_ops (q : ℝ) (k : ℕ) :
    (geometric q k).ops ≤ k := by
  suffices ∀ a, (walk q k a).ops = k from (this 1).le
  induction k with
  | zero => simp [walk]
  | succ k ih => simp [walk,ih]

/-- No coefficient extraction at intermediate dimensions. -/
def pairs (A : Mat n) (x : Vec n) : ℕ → Work (Vec n)
  | 0 => ⟨x,0⟩
  | i+1 =>
    let y := pairs A x i
    let t := mv Aᵀ y.val
    let u := mv A t.val
    ⟨u.val,y.ops+t.ops+u.ops⟩

theorem pairs_spec (A : Mat n) (x : Vec n) (z : ℕ) :
    (pairs A x z).val = (A*Aᵀ)^z *ᵥ x ∧ (pairs A x z).ops = 4*z*nnz A := by
  induction z with
  | zero => simp [pairs]
  | succ z ih =>
    simp only [pairs,mv_val,mv_ops,nnz_trans,ih.1,ih.2,mulVec_mulVec,pow_succ',Matrix.mul_assoc]
    exact ⟨trivial,by ring⟩

def collect (P : ℕ) (A : Mat n) (R : PowerApply.Pair n r) (z : ℕ) : Work (Mat r) :=
  let h := halving (P+2)
  let v := geometric h.val r
  let x := R.fwd v.val
  let y := pairs A x.val z
  let t := R.adj y.val
  let b := unpack P r t.val
  ⟨b.val,h.ops+v.ops+x.ops+y.ops+t.ops+b.ops⟩

theorem collect_val (A : Mat n) {R : PowerApply.Pair n r} (hr : R.Valid)
    (h : ∀ i j, Fits P (moment A R.mat z i j)) :
    (collect P A R z).val = moment A R.mat z := by
  have he : (R.matᵀ *ᵥ ((A*Aᵀ)^z *ᵥ (R.mat *ᵥ powers P))) =
      (rows P (moment A R.mat z)).val := by
    rw [rows_val,moment,mulVec_mulVec,mulVec_mulVec,Matrix.mul_assoc]
  dsimp only [collect]
  rw [hr.adj,(pairs_spec _ _ _).1,hr.fwd,inverse_base,geometric_val,he]
  exact unpack_rows h

def collectBudget (P N c z r : ℕ) :=
  P+2+r+c+4*z*N+c+(P+r*r*(4*P+15))

theorem collect_ops (P : ℕ) (A : Mat n) {R : PowerApply.Pair n r} (hr : R.Valid) (z : ℕ) :
    (collect P A R z).ops ≤ collectBudget P (nnz A) R.cost z r := by
  dsimp only [collect,collectBudget]
  rw [(halving_spec _).2,(pairs_spec _ _ _).2]
  apply Nat.add_le_add _ (unpack_ops _ _ _)
  apply Nat.add_le_add _ (hr.adj_ops _)
  apply Nat.add_le_add_right
  apply Nat.add_le_add _ (hr.fwd_ops _)
  exact Nat.add_le_add_left (geometric_ops _ _) _

theorem moment_budget (hL : 1 ≤ L) (hj : j ≤ L) (hz : z ≤ 20*L+1) :
    L+(4*L+(4*L+z*(2*L+2*(j+3)))) ≤ 10000*L^2 := by
  have h : 2*L+2*(j+3) ≤ 10*L := by omega
  have he := Nat.mul_le_mul hz h
  have hs : L ≤ L^2 := Nat.le_self_pow (by decide) _
  linarith

theorem collect_spec {A : Mat n} (hL : 1 ≤ L) (hj : j ≤ L) (hn : n ≤ 2^L)
    (hA : ∀ i k, Fits (j+3) (A i k)) (k : ℕ) (w : FastEmbed.Ω n) (hz : z ≤ 20*L+1) :
    let R := PowerApply.sketch n k L w
    let H := collect (10000*L^2) A R z
    H.val = moment A R.mat z ∧
      H.ops ≤ collectBudget (10000*L^2) (nnz A) ((L+1)*FastEmbed.order n)
        z (FastEmbed.width n k L) := by
  have h := PowerApply.sketch_valid k hn w
  refine ⟨collect_val _ h (fun i s => ?_),collect_ops _ _ h z⟩
  exact (moment_size hA (Walsh.sketch_fit hn k w) hn z i s).mono (moment_budget hL hj hz)

theorem congruence (A : Mat n) (R : Rect n r) (a : ℝ) (t : ℕ) :
    let F := (a • (A*Aᵀ))^t * R
    Fᵀ*F = (a^(2*t)) • moment A R (2*t) ∧
    (Aᵀ*F)ᵀ*(Aᵀ*F) = (a^(2*t)) • moment A R (2*t+1) := by
  intro F
  have hf : F = (a^t) • ((A*Aᵀ)^t * R) := by
    unfold F
    rw [smul_pow,Matrix.smul_mul]
  rw [hf]
  simp only [moment,transpose_smul,transpose_mul,transpose_pow,transpose_transpose,
    Matrix.mul_smul,Matrix.smul_mul,smul_smul,two_mul,pow_add,pow_one,Matrix.mul_assoc]
  constructor
  · trivial
  · have hv : A * (Aᵀ * ((A*Aᵀ)^t * R)) = (A*Aᵀ)^t * (A * (Aᵀ * R)) := by
      rw [← Matrix.mul_assoc A Aᵀ, ← Matrix.mul_assoc A Aᵀ, ← Matrix.mul_assoc,
        ← Matrix.mul_assoc ((A*Aᵀ)^t),← pow_succ',← pow_succ]
    rw [hv]

/-- Recover the entire small system from two integer moments.
A denotes the integral matrix and t its dyadic scale. -/
theorem small_formula (A : Mat n) (R : Rect n r) (u t : ℝ) (L : ℕ) :
    let C := t • A
    let F := PowerApply.filter C R u L
    let a := (16*u)⁻¹ * (t*t)
    let s := a^(20*L)
    PowerApply.small C F u =
      u • (s • moment A R (20*L) + 1) + (t*t*s) • moment A R (20*L+1) := by
  intro C F a s
  have hf : F = (a • (A*Aᵀ))^(10*L) * R := by
    simp only [F,C,a,PowerApply.filter,transpose_smul,Matrix.smul_mul,
      Matrix.mul_smul,smul_smul]
  have h := congruence A R a (10*L)
  rw [show 2*(10*L)=20*L by ring] at h
  obtain ⟨h₁,h₂⟩ := h
  rw [← hf] at h₁ h₂
  have he : Cᵀ * F = t • (Aᵀ * F) := by rw [show C = t • A by rfl,transpose_smul,Matrix.smul_mul]
  rw [PowerApply.small, Switch.primal,h₁,one_smul,he,transpose_smul,
    Matrix.smul_mul,Matrix.mul_smul,smul_smul,h₂,smul_smul]

def times (x : ℝ) : ℕ → Work ℝ
  | 0 => ⟨1,0⟩
  | p+1 =>
    let y := times x p
    ⟨y.val*x,y.ops+1⟩

theorem times_spec (x : ℝ) (p : ℕ) : (times x p).val = x^p ∧ (times x p).ops = p := by
  induction p with
  | zero => simp [times]
  | succ p ih => simp only [times,ih.1,ih.2,pow_succ,and_self]

/-- Two packed calls, dyadic scaling, four scalar operations before the
power and one after, followed by five slots per dense matrix entry. -/
def core (L j : ℕ) (A : Mat n) (R : PowerApply.Pair n r) (u : ℝ) : Work (Mat r) :=
  let M := collect (10000*L^2) A R (20*L)
  let N := collect (10000*L^2) A R (20*L+1)
  let t := halving (j+2)
  let b := t.val*t.val
  let s := times ((16*u)⁻¹*b) (20*L)
  ⟨u • (s.val • M.val + 1) + (b*s.val) • N.val,
    M.ops+N.ops+t.ops+s.ops+5+5*r^2⟩

def coreBudget (L j N c r : ℕ) :=
  collectBudget (10000*L^2) N c (20*L) r +
  collectBudget (10000*L^2) N c (20*L+1) r + (j+2) + 20*L + 5 + 5*r^2

def scaled (j : ℕ) (A : Mat n) := (bound (j+2))⁻¹ • A

theorem core_spec {A : Mat n} (hL : 1 ≤ L) (hj : j ≤ L) (hn : n ≤ 2^L)
    (hA : ∀ i k, Fits (j+3) (A i k)) (k : ℕ) (w : FastEmbed.Ω n) (u : ℝ) :
    let R := PowerApply.sketch n k L w
    let G := core L j A R u
    let C := scaled j A
    let F := PowerApply.filter C R.mat u L
    G.val = PowerApply.small C F u ∧
      G.ops ≤ coreBudget L j (nnz A) ((L+1)*FastEmbed.order n) (FastEmbed.width n k L) := by
  obtain ⟨hm,hmc⟩ := collect_spec hL hj hn hA k w (z := 20*L) (Nat.le_succ _)
  obtain ⟨hn',hnc⟩ := collect_spec hL hj hn hA k w (le_refl (20*L+1))
  dsimp only [core,scaled,coreBudget]
  rw [hm,hn',(halving_spec _).1,(times_spec _ _).1,small_formula,(halving_spec _).2,
    (times_spec _ _).2]
  refine ⟨rfl,?_⟩
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add_right (Nat.add_le_add hmc hnc) _) _) _) _

#print axioms core_spec
end Moments

section Input
variable {j B : ℕ}

theorem fixed_zero (U B : ℕ) : fixed U B 0 = 0 := by
  have h := bound_pos (U+B)
  rw [fixed_eq,mul_zero,max_eq_right (by linarith),min_eq_right h.le]
  simpa using digit_spec (P := U+B) (z := 0) (x := 0) (by simpa using h.le) (by norm_num)

theorem fixed_unit {x : ℝ} (B : ℕ) (hx : |x| ≤ 1) :
    |fixed 0 B x| ≤ bound B := by
  have ht := bound_pos B
  have hh : |bound B * x| ≤ bound B := by
    rw [abs_mul,abs_of_pos ht]
    exact mul_le_of_le_one_right ht.le hx
  obtain ⟨h₁,h₂⟩ := abs_le.mp hh
  obtain ⟨z,he,hz⟩ := digit_round (hh.trans (le_add_of_nonneg_right (by norm_num)))
  rw [fixed_eq,zero_add,max_eq_right h₁,min_eq_right h₂,he]
  have ha : |(z:ℝ)| < bound B + 1 := by
    calc
      _ = |(z:ℝ)-bound B*x+bound B*x| := by rw [sub_add_cancel]
      _ ≤ _ := abs_add_le _ _
      _ < _ := by linarith
  unfold bound at ha ⊢
  have hz' : |z| < (2:ℤ)^B+1 := by exact_mod_cast ha
  exact_mod_cast Int.lt_add_one_iff.mp hz'

/-- Only stored entries are rounded. The operation count reserves an
extra zero test and an extra multiplication for the scaled copy C. -/
def integerize (j : ℕ) (A : Mat n) : Work (Mat n) :=
  let y := fun i l => quantize 0 (j+2) (A i l)
  ⟨Matrix.of fun i l => if l ∈ colsOf A i then (y i l).val else 0,
    (∑ i, ∑ l ∈ colsOf A i, ((y i l).ops+2)) + (halving (j+2)).ops⟩

theorem integerize_val (j : ℕ) (A : Mat n) :
    (integerize j A).val = intMat 0 (j+2) A := by
  ext i l
  by_cases h : A i l = 0
  · simp [integerize,colsOf,intMat,h,fixed_zero]
  · simp [integerize,colsOf,intMat,h,fixed]

theorem integerize_ops (j : ℕ) (A : Mat n) :
    (integerize j A).ops ≤ nnz A * (scalarCost 0 (j+2)+2) + (j+2) := by
  simp only [integerize,(halving_spec _).2]
  apply Nat.add_le_add_right
  rw [nnz,Finset.sum_mul]
  refine sum_le_sum fun i _ => ?_
  refine (sum_le_sum (s:=colsOf A i) (fun l _ =>
    Nat.add_le_add_right (quantize_ops 0 (j+2) (A i l)) 2)).trans_eq ?_
  rw [sum_const,smul_eq_mul]
  rfl

def rounded (j : ℕ) (A : Mat n) := scaled j (integerize j A).val

theorem scaled_nnz (j : ℕ) (A : Mat n) : nnz (scaled j A) ≤ nnz A := by
  refine sum_le_sum fun i _ => card_le_card ?_
  intro l h
  refine mem_filter.mpr ⟨mem_univ _,fun hx => (mem_filter.mp h).2 ?_⟩
  simp [scaled,hx]

theorem integerize_nnz (j : ℕ) (A : Mat n) : nnz (integerize j A).val ≤ nnz A := by
  rw [integerize_val]
  refine sum_le_sum fun i _ => card_le_card ?_
  intro l h
  refine mem_filter.mpr ⟨mem_univ _,fun hx => (mem_filter.mp h).2 ?_⟩
  simp [intMat,hx,fixed_zero]

theorem integerize_fits (j : ℕ) (A : Mat n) (i k : Fin n) :
    Fits (j+3) ((integerize j A).val i k) := by
  rw [integerize_val]
  simpa [intMat,show j+2+1 = j+3 by omega] using fixed_fits 0 (j+2) (A i k)

theorem rounded_entry (j : ℕ) {A : Mat n} (hA : ∀ i l, |A i l| ≤ 1) (i l : Fin n) :
    |rounded j A i l| ≤ 1 ∧ |rounded j A i l - A i l| ≤ (bound (j+2))⁻¹ := by
  simp only [rounded,scaled,integerize_val,Matrix.smul_apply,smul_eq_mul,intMat,Matrix.of_apply]
  have h := bound_pos (j+2)
  constructor
  · rw [abs_mul,abs_of_pos (inv_pos.mpr h),inv_mul_le_iff₀ h,mul_one]
    exact fixed_unit _ (hA i l)
  · have hi : |A i l| ≤ bound 0 := by simpa [bound] using hA i l
    exact (fixed_error _ hi).trans (mul_le_of_le_one_right (inv_pos.mpr h).le (by norm_num))

theorem rounded_error (j : ℕ) {A : Mat n} (hA : ∀ i l, |A i l| ≤ 1) (x : Vec n) :
    len2 ((rounded j A - A) *ᵥ x) ≤ Power.scale n j / 16 * len2 x := by
  let r := (bound (j+2))⁻¹
  let Z := rounded j A - A
  have hr (i : Fin n) : len2 (Z i) ≤ n * r^2 := by
    rw [len2_sum]
    refine (sum_le_sum (s:=univ) (fun l _ =>
      (sq_abs (Z i l)).ge.trans (pow_le_pow_left₀ (abs_nonneg _) (rounded_entry j hA i l).2 2))).trans_eq ?_
    simp [r]
  have ha (i : Fin n) : ((Z *ᵥ x) i)^2 ≤ n * r^2 * len2 x :=
    (sum_mul_sq_le_sq_mul_sq univ (Z i) x).trans
      (by rw [← len2_sum,← len2_sum]; exact mul_le_mul_of_nonneg_right (hr i) (len2_nonneg x))
  rw [len2_sum]
  refine (sum_le_sum (s:=univ) (fun i _ => ha i)).trans_eq ?_
  have he : (bound (j+2))^2 = 4^j*16 := by
    unfold bound
    rw [← pow_mul,Nat.mul_comm,pow_mul,pow_add]
    norm_num
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,r,inv_pow,he,Power.scale]
  ring

end Input

section Correction
variable {r L a b : ℕ} {u : ℝ}

/-- The maximum coordinate magnitude is found by a linear scan. -/
def peak : {n : ℕ} → Vec n → Work ℝ
  | 0,_ => ⟨0,0⟩
  | n+1,v =>
    let y := peak (n:=n) (Fin.tail v)
    ⟨max (max (v 0) (-(v 0))) y.val,y.ops+3⟩

theorem peak_ops (x : Vec n) : (peak x).ops = 3*n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [peak,ih,mul_add]

theorem peak_spec (x : Vec n) :
    0 ≤ (peak x).val ∧ (∀ i, |x i| ≤ (peak x).val) ∧ (peak x).val^2 ≤ len2 x := by
  induction n with
  | zero => simp [peak,len2_sum]
  | succ n ih =>
    obtain ⟨hp,hi,hq⟩ := ih (Fin.tail x)
    rw [peak]
    dsimp only
    rw [← abs_eq_max_neg]
    refine ⟨le_max_of_le_right hp,?_,?_⟩
    · intro i
      exact Fin.cases (le_max_left _ _) (fun i => (hi i).trans (le_max_right _ _)) i
    · have he : len2 x = x 0 ^ 2 + len2 (Fin.tail x) := by
        rw [len2_sum,len2_sum,Fin.sum_univ_succ]
        rfl
      rw [he]
      rcases le_total |x 0| (peak (Fin.tail x)).val with h|h
      · rw [max_eq_right h]
        exact hq.trans (le_add_of_nonneg_left (sq_nonneg _))
      · rw [max_eq_left h,sq_abs]
        exact le_add_of_nonneg_right (len2_nonneg _)

def unitVec (x : Vec n) := (peak x).val⁻¹ • x

theorem scale_back (x : Vec n) : (peak x).val • unitVec x = x := by
  by_cases h : (peak x).val = 0
  · have hx : x = 0 := by
      funext i
      exact abs_nonpos_iff.mp (((peak_spec x).2.1 i).trans h.le)
    rw [h,zero_smul,hx]
  · exact smul_inv_smul₀ h x

theorem unitVec_le (x : Vec n) (i : Fin n) : |unitVec x i| ≤ 1 := by
  have h := peak_spec x
  have he := h.2.1 i
  by_cases hp : (peak x).val = 0
  · simp [unitVec,hp]
  have hl := lt_of_le_of_ne h.1 (Ne.symm hp)
  rw [unitVec,Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr hl),
    inv_mul_le_iff₀ hl,mul_one]
  exact he

def Entry (A : Rect m n) (a : ℕ) := ∀ i j, |A i j| ≤ bound a

theorem Entry.mono {A : Rect m n} (hA : Entry A a) (hab : a ≤ b) : Entry A b :=
  fun i j => (hA i j).trans (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hab)

theorem Entry.mul {A : Rect m n} {B : Rect n r} (hA : Entry A a) (hB : Entry B b)
    (hn : n ≤ 2^L) : Entry (A*B) (L+(a+b)) := by
  intro i j
  have hn' : (n:ℝ) ≤ bound L := by unfold bound; exact_mod_cast hn
  rw [bound_add,bound_add,Matrix.mul_apply]
  refine (sum_abs (a:=bound a*bound b) (v:=fun l => A i l * B l j) ?_).trans
    (mul_le_mul_of_nonneg_right hn' (mul_pos (bound_pos _) (bound_pos _)).le)
  intro l
  rw [abs_mul]
  exact mul_le_mul (hA _ _) (hB _ _) (abs_nonneg _) (bound_pos _).le

theorem Entry.smul {A : Rect m n} (hA : Entry A a) {s : ℝ} (hs : |s| ≤ bound b) :
    Entry (s • A) (b+a) := by
  intro i j
  rw [Matrix.smul_apply,smul_eq_mul,abs_mul,bound_add]
  exact mul_le_mul hs (hA _ _) (abs_nonneg _) (bound_pos _).le

theorem Entry.power {A : Mat n} {R : Rect n r} (hA : Entry A a) (hR : Entry R b)
    (hn : n ≤ 2^L) (z : ℕ) : Entry (A^z * R) (b+z*(L+a)) := by
  induction z with
  | zero => simpa using hR
  | succ z ih =>
    rw [pow_succ', Matrix.mul_assoc]
    exact (hA.mul ih hn).mono (le_of_eq (by ring))

theorem Y_bound {C : Mat n} {R : Rect n r} (hL : 1 ≤ L) (hn : n ≤ 2^L)
    (hu : 0 < u) (hi : u⁻¹ ≤ bound (2*L)) (hC : ∀ i j, |C i j| ≤ 1) (hR : Entry R (4*L)) :
    Entry (Cᵀ * PowerApply.filter C R u L) (50*L^2) := by
  have ht : Entry C 0 := by simpa [Entry,bound] using hC
  have hw : Entry Cᵀ 0 := fun i j => ht j i
  have hs : |(16*u)⁻¹| ≤ bound (2*L) := by
    rw [abs_of_pos (by positivity)]
    exact (one_div_le_one_div_of_le hu (show u ≤ 16*u by linarith) |>.trans
      (by simpa [one_div] using hi)) |>.trans' (by simp)
  have hq := ((ht.mul hw hn).smul hs).power hR hn (10*L)
  have hl : L ≤ L^2 := Nat.le_self_pow (by decide) _
  exact (hw.mul hq hn).mono (by linarith)

theorem sq_entry (x : Vec n) (i : Fin n) : (x i)^2 ≤ len2 x := by
  rw [len2_sum]
  exact single_le_sum (f:=fun j => x j ^ 2) (fun j _ => sq_nonneg _) (mem_univ i)

theorem small_lower (C : Mat n) (F : Rect n r) (hu : 0 < u) (x : Vec r) :
    u * len2 x ≤ x ⬝ᵥ (PowerApply.small C F u *ᵥ x) := by
  rw [PowerApply.small,add_mulVec,dotProduct_add,smul_mulVec,dotProduct_smul,smul_eq_mul,
    Recursive.primal_form,← mulVec_mulVec,dotProduct_transpose_mulVec]
  change _ ≤ u * (len2 (F *ᵥ x) + 1*len2 x) + len2 ((Cᵀ*F) *ᵥ x)
  linarith only [mul_nonneg hu.le (len2_nonneg (F *ᵥ x)),len2_nonneg ((Cᵀ*F) *ᵥ x)]

theorem small_entry (C : Mat n) (F : Rect n r) (hu : 0 < u) (i j : Fin r) :
    |(PowerApply.small C F u)⁻¹ i j| ≤ u⁻¹ := by
  let H := PowerApply.small C F u
  let x := H⁻¹ *ᵥ Pi.single j 1
  have he : H *ᵥ x = Pi.single j 1 := by
    have hh := (isUnit_iff_isUnit_det _).mp (PowerApply.small_pos C F hu).isUnit
    rw [show x = H⁻¹ *ᵥ Pi.single j 1 from rfl,mulVec_mulVec,mul_nonsing_inv _ hh,one_mulVec]
  have h : u * len2 x ≤ x j := by
    have h₀ : u*len2 x ≤ x ⬝ᵥ (H *ᵥ x) := small_lower C F hu x
    rwa [he,dotProduct_single,mul_one] at h₀
  have hp : 0 ≤ x j := (mul_nonneg hu.le (len2_nonneg x)).trans h
  have hj : x j ≤ u⁻¹ := by
    rcases hp.eq_or_lt with he'|hp'
    · rw [← he']; exact (inv_pos.mpr hu).le
    have hh := (mul_le_mul_of_nonneg_left (sq_entry x j) hu.le).trans h
    apply le_of_mul_le_mul_right _ hp'
    rw [← mul_le_mul_iff_right₀ hu,mul_inv_cancel_left₀ hu.ne',← sq]
    exact hh
  have hk := ((mul_le_mul_of_nonneg_left (sq_entry x i) hu.le).trans h).trans hj
  have hi : |x i| ≤ u⁻¹ := by
    apply le_of_sq_le_sq _ (inv_pos.mpr hu).le
    rw [sq_abs,sq (u⁻¹),le_inv_mul_iff₀ hu]
    exact hk
  simpa [x,H,mulVec_single_one] using hi

theorem normalized_bound {J : Rect n r} (hL : 1 ≤ L) (hn : n ≤ 2^L)
    (hj : Entry J (50*L^2)) (x : Vec n) (i : Fin r) :
    |(Jᵀ *ᵥ unitVec x) i| ≤ 2^(120*L^2) := by
  have hn' : (n:ℝ) ≤ bound L := by unfold bound; exact_mod_cast hn
  have h : (n:ℝ)*bound (50*L^2) ≤ bound (120*L^2) := by
    refine (mul_le_mul_of_nonneg_right hn' (bound_pos _).le).trans ?_
    rw [← bound_add]
    have hp : L ≤ L^2 := Nat.le_self_pow (by decide) _
    exact pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega : L+50*L^2 ≤ 120*L^2)
  refine (sum_abs (v:=fun s => J s i * unitVec x s) (a:=bound (50*L^2)) ?_).trans h
  intro s
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (unitVec_le x s)).trans (hj s i)

/-- Normalize the operand even on a failed path. The guarded reciprocal
also handles the zero vector. w is the already prepared small inverse. -/
def correction (L : ℕ) (J : PowerApply.Pair n r) (w : Vec r) (u : ℝ) (x : Vec n) :
    Work (Vec n) :=
  let M := peak x
  let y := quotient 1 M.val • x
  let b := J.adj y
  let z := act L r w b.val
  let v := J.fwd z.val
  ⟨M.val • (u⁻¹ • (y-v.val)), M.ops+2+n+b.ops+z.ops+v.ops+3*n+1⟩

theorem correction_cost (hL : 1 ≤ L) {J : PowerApply.Pair n r}
    (hj : J.Valid) (w : Vec r) (u : ℝ) (x : Vec n) :
    (correction L J w u x).ops ≤ 2*J.cost + 100000*L^2*(1+r+r) + 7*n+3 := by
  let b := J.adj (quotient 1 (peak x).val • x)
  let z := act L r w b.val
  change (peak x).ops+2+n+b.ops+z.ops+(J.fwd z.val).ops+3*n+1 ≤ _
  have hb : b.ops ≤ J.cost := hj.adj_ops _
  have hz : z.ops ≤ 100000*L^2*(1+r+r) := act_cost hL _ _ _
  rw [peak_ops]
  linarith only [hb,hz,hj.fwd_ops z.val]

theorem correction_diff {J : PowerApply.Pair n r} (hj : J.Valid)
    (L : ℕ) (w : Vec r) (D : Mat r) (u : ℝ) (x : Vec n) :
    let b := J.matᵀ *ᵥ unitVec x
    let e := (act L r w b).val - D *ᵥ b
    (correction L J w u x).val - Switch.changeSide J.mat u D *ᵥ x =
      -((peak x).val • (u⁻¹ • (J.mat *ᵥ e))) := by
  intro b e
  have h : Switch.changeSide J.mat u D *ᵥ x =
      (peak x).val • (u⁻¹ • (unitVec x - J.mat *ᵥ (D *ᵥ b))) := by
    conv_lhs => arg 2; rw [← scale_back x]
    rw [mulVec_smul,Switch.changeSide,smul_mulVec,sub_mulVec,one_mulVec,
      ← mulVec_mulVec,← mulVec_mulVec]
  have he : (correction L J w u x).val =
      (peak x).val • (u⁻¹ • (unitVec x - J.mat *ᵥ (act L r w b).val)) := by
    dsimp only [correction,b,unitVec]
    rw [quotient_div,one_div,hj.adj,hj.fwd]
  rw [h,he,← smul_sub,← smul_sub,sub_sub_sub_cancel_left,← neg_sub,
    smul_neg,smul_neg]
  unfold e
  rw [mulVec_sub]

theorem small_vector {x : Vec r} {t : ℝ} (ht : 0 ≤ t) (hx : len2 x ≤ t^2)
    (i : Fin r) : |x i| ≤ t := by
  apply le_of_sq_le_sq _ ht
  rw [sq_abs]
  exact (sq_entry x i).trans hx

theorem amplified {J : Rect n r} (hn : n ≤ 2^L)
    (hr : r ≤ 2^(2*L)) (hj : Entry J (50*L^2)) (hu : 0 < u)
    (hi : u⁻¹ ≤ bound (2*L)) (e : Vec r)
    (he : len2 e ≤ ((bound (9000*L^2))⁻¹)^2) :
    len2 (u⁻¹ • (J *ᵥ e)) ≤ ((bound (1000*L))⁻¹)^2 := by
  have hr' : (r:ℝ) ≤ bound (2*L) := by unfold bound; exact_mod_cast hr
  have hn' : (n:ℝ) ≤ bound L := by unfold bound; exact_mod_cast hn
  have ha := bound_pos (9000*L^2)
  have hb := bound_pos (50*L^2)
  have hc := bound_pos (2*L)
  have hd := bound_pos L
  have hp : L ≤ L^2 := Nat.le_self_pow (by decide) _
  let W := bound (2*L) * (bound (2*L)*(bound (50*L^2)*(bound (9000*L^2))⁻¹))
  have ht : bound L * W ≤ (bound (1000*L))⁻¹ := by
    unfold W
    rw [← mul_assoc (bound (2*L)) (bound (50*L^2)),← mul_assoc (bound (2*L)),
      ← mul_assoc (bound L),← div_eq_mul_inv,← one_div (bound (1000*L)),
      div_le_div_iff₀ ha (bound_pos _),one_mul]
    repeat rw [← bound_add]
    apply pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    omega
  have h (i : Fin n) : |(u⁻¹ • (J *ᵥ e)) i| ≤ W := by
    rw [Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr hu)]
    refine mul_le_mul hi ?_ (abs_nonneg _) hc.le
    refine (sum_abs (v := fun s => J i s * e s) (a:=bound (50*L^2)*(bound (9000*L^2))⁻¹)
      ?_).trans (mul_le_mul_of_nonneg_right hr' (by positivity))
    intro s
    rw [abs_mul]
    exact mul_le_mul (hj i s) (small_vector (inv_pos.mpr ha).le he s) (abs_nonneg _) hb.le
  have hs : (n:ℝ) ≤ (bound L)^2 :=
    hn'.trans (by simpa using pow_le_pow_right₀ (bound_one L) (by decide : 1 ≤ 2))
  rw [len2_sum]
  calc
    _ ≤ ∑ _ : Fin n, W^2 := by
      refine sum_le_sum fun i _ => ?_
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (h i) 2
    _ = n*W^2 := by simp
    _ ≤ (bound L * W)^2 := by rw [mul_pow (bound L) W]; exact mul_le_mul_of_nonneg_right hs (sq_nonneg _)
    _ ≤ _ := pow_le_pow_left₀ (by unfold W; positivity) ht 2

theorem correction_error {J : PowerApply.Pair n r} {D : Mat r}
    (hL : 1 ≤ L) (hn : n ≤ 2^L) (hr : r ≤ 2^(2*L))
    (hu : 0 < u) (hi : u⁻¹ ≤ bound (2*L)) (hv : J.Valid)
    (hj : Entry J.mat (50*L^2)) (hD : Entry D (120*L^2)) (x : Vec n) :
    len2 ((correction L J (prepare L D).val u x).val - Switch.changeSide J.mat u D *ᵥ x) ≤
      (1 / (2:ℝ)^(1000*L))^2 * len2 x := by
  let b := J.matᵀ *ᵥ unitVec x
  let e := (act L r (prepare L D).val b).val - D *ᵥ b
  have he : len2 e ≤ ((bound (9000*L^2))⁻¹)^2 :=
    ((act_spec hL hr hr hD).2 b).2 (normalized_bound hL hn hj x)
  have ha := amplified hn hr hj hu hi e he
  rw [correction_diff hv]
  let v := u⁻¹ • (J.mat *ᵥ e)
  have hs : len2 (-((peak x).val • v)) = (peak x).val^2 * len2 v := by
    simp only [len2_sum,Pi.neg_apply,Pi.smul_apply,smul_eq_mul,neg_sq,mul_pow,Finset.mul_sum]
  rw [hs,mul_comm ((peak x).val^2),one_div]
  exact mul_le_mul ha (peak_spec x).2.2 (sq_nonneg _) (sq_nonneg _)

def factor (L : ℕ) (C : Mat n) (R : PowerApply.Pair n r) (u : ℝ) :=
  (PowerApply.Pair.sparse C).flip.comp (PowerApply.filtered C R u L)

theorem factor_spec (L : ℕ) (C : Mat n) {R : PowerApply.Pair n r} (hr : R.Valid) (u : ℝ) :
    let J := factor L C R u
    J.Valid ∧ J.mat = Cᵀ * PowerApply.filter C R.mat u L ∧
      J.cost = 2*nnz C + (10*L*(4*nnz C+n+2)+R.cost) :=
  ⟨(PowerApply.Pair.sparse_valid C).flip.comp (PowerApply.filtered_spec C R u L hr).1,rfl,rfl⟩
