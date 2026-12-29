module
public import TR31.BinaryLeaf
public import Mathlib.Data.ZMod.Basic

/-! Binary dual evaluation by multilinear expansion. Each transform records at
most three basis summands per input coordinate. Each leaf of the expansion
returns an entire row of the proposed dual matrix as a binary integer. -/

@[expose] public section
namespace TR31.Binary

def choices (g i : ℕ) := g >>> (24*i)

/-- The next coordinate is stored as one plus its zero-based index.
Zero denotes a zero summand. -/
def step (r : ℕ → ℕ) (n y z : ℕ) :=
  let j := z % 256
  let b := 1 <<< ((j-1)%n)
  bif Nat.beq j 0 then 0 else
  bif Nat.beq (y &&& b) 0 then r (y ||| b) else 0

def go (u : ℕ → ℕ) (g n : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, y => u y
  | p+1, a, y =>
    let d := choices g (a.log2 % n)
    let f := step (go u g n p (tail a)) n y
    (f d ^^^ f (d >>> 8)) ^^^ f (d >>> 16)

def run (u g : ℕ → ℕ) (p n : ℕ) : ℕ → List (ℕ × ℕ) → Bool
  | _, [] => true
  | j, (i,a)::t => Nat.beq (go u (g i) n p a 0) (1 <<< j) && run u g p n (j+1) t

lemma run_spec {u g : ℕ → ℕ} {p n j : ℕ} {xs : List (ℕ × ℕ)}
    (h : run u g p n j xs = true) (i : Fin xs.length) :
    go u (g xs[i.val].1) n p xs[i.val].2 0 = 1 <<< (j+i.val) := by
  induction xs generalizing j with
  | nil => exact Fin.elim0 i
  | cons a xs ih =>
    rcases a with ⟨q,x⟩
    rw [run,Bool.and_eq_true] at h
    cases i using Fin.cases with
    | zero => simpa using h.1
    | succ i =>
      have e := ih h.2 i
      simpa [Fin.val_succ,Nat.add_assoc,Nat.add_comm 1] using e

noncomputable section
abbrev K := ZMod 2
abbrev Vec (n : ℕ) := Fin n → K
abbrev Form (p n : ℕ) := Vec n [⋀^Fin p]→ₗ[K] K

variable {p n : ℕ}
def encode : {p : ℕ} → (Fin p → Fin n) → ℕ
  | 0, _ => 0
  | p+1, f => 2^(f 0).val ||| encode (p := p) (f ∘ Fin.succ)

lemma encode_bit (f : Fin p → Fin n) (j : ℕ) :
    (encode f).testBit j = true ↔ ∃ i, (f i).val = j := by
  induction p with
  | zero => simp [encode]
  | succ p ih =>
    rw [encode,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq,ih,
      Fin.exists_fin_succ]
    rfl

def readBit (x i : ℕ) : K := if x.testBit i then 1 else 0

lemma readBit_zero (i : ℕ) : readBit 0 i = 0 := by simp [readBit]

lemma readBit_xor (x y i : ℕ) : readBit (x ^^^ y) i = readBit x i + readBit y i := by
  simp only [readBit,Nat.testBit_xor]
  cases x.testBit i <;> cases y.testBit i <;> decide

def basis (i : Fin n) : Vec n := Pi.basisFun K (Fin n) i

def clean (f : Fin p → Fin n) (y : ℕ) : Prop :=
  Function.Injective f ∧ ∀ i, y.testBit (f i).val = false

lemma clean_cons (f : Fin p → Fin n) (x : Fin n) (y : ℕ) :
    clean (Fin.cons x f) y ↔ y.testBit x.val = false ∧ clean f (y ||| 2^x.val) := by
  simp only [clean,Fin.cons_injective_iff,Fin.forall_fin_succ,Fin.cons_zero,Fin.cons_succ,
    Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_false_iff,decide_eq_false_iff_not,
    Fin.val_inj,Set.mem_range,not_exists]
  simp only [forall_and]
  constructor
  · rintro ⟨⟨h₁,h₂⟩,h₃,h₄⟩
    exact ⟨h₃,h₂,h₄,fun i => Ne.symm (h₁ i)⟩
  · rintro ⟨h₃,h₂,h₄,h₁⟩
    exact ⟨⟨fun i => Ne.symm (h₁ i),h₂⟩,h₃,h₄⟩

open scoped Classical in
def Reads (A : Form p n) (u : ℕ → ℕ) (i y : ℕ) : Prop :=
  ∀ f : Fin p → Fin n, A (basis ∘ f) =
    if clean f y then readBit (u (y ||| encode f)) i else 0

lemma curry_basis (A : Form (p+1) n) (x : Fin n) (f : Fin p → Fin n) :
    A.curryLeft (basis x) (basis ∘ f) = A (basis ∘ Fin.cons x f) := by
  rw [AlternatingMap.curryLeft_apply_apply]
  congr 1
  funext j
  cases j using Fin.cases <;> rfl

lemma Reads.next {A : Form (p+1) n} {u i y} (h : Reads A u i y)
    (x : Fin n) (hx : y.testBit x.val = false) :
    Reads (A.curryLeft (basis x)) u i (y ||| 2^x.val) := by
  intro f
  rw [curry_basis,h]
  simp only [encode,Fin.cons_zero,Nat.or_assoc]
  have hc : (Fin.cons x f) ∘ Fin.succ = f := by ext; simp
  rw [hc]
  by_cases he : clean f (y ||| 2^x.val)
  · rw [ite_eq_left he,ite_eq_left ((clean_cons _ _ _).mpr ⟨hx,he⟩)]
  · rw [ite_eq_right he,ite_eq_right (mt ((clean_cons _ _ _).mp · |>.2) he)]

lemma Reads.vanish {A : Form (p+1) n} {u i y} (h : Reads A u i y)
    (x : Fin n) (hx : y.testBit x.val ≠ false) :
    A.curryLeft (basis x) = 0 := by
  apply (Pi.basisFun K (Fin n)).ext_alternating
  intro f _
  change A.curryLeft (basis x) (basis ∘ f) = 0
  rw [curry_basis,h,ite_eq_right]
  exact mt ((clean_cons _ _ _).mp · |>.1) hx

lemma bit_empty (y j : ℕ) : y &&& 2^j = 0 ↔ y.testBit j = false := by
  constructor
  · intro h
    have hh := congrArg (fun x : ℕ => x.testBit j) h
    simpa [Nat.testBit_and,Nat.testBit_two_pow] using hh
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : j = i
    · subst i; simp [Nat.testBit_and,h]
    · simp [Nat.testBit_and,hi]

variable [NeZero n]
def one (z : ℕ) : Vec n :=
  if z % 256 = 0 then 0 else basis (Fin.ofNat n (z%256-1))

def transform (g : ℕ) (j : Fin n) : Vec n :=
  let d := choices g j.val
  one d + one (d >>> 8) + one (d >>> 16)

theorem Reads.eval {u : ℕ → ℕ} {i : ℕ} {A : Form p n} {y : ℕ}
    (h : Reads A u i y) (g a : ℕ) :
    readBit (go u g n p a y) i = A (transform g ∘ slot p n a) := by
  induction p generalizing y a with
  | zero =>
    have hf : (transform g ∘ slot 0 n a) = basis ∘ slot 0 n a := funext (fun i => Fin.elim0 i)
    have hc : clean (slot 0 n a) y := ⟨Function.injective_of_subsingleton _,fun i => Fin.elim0 i⟩
    rw [hf,h,ite_eq_left hc,encode,Nat.or_zero,go]
  | succ p ih =>
    let v := transform g ∘ slot p n (tail a)
    have hs (z : ℕ) : readBit (step (go u g n p (tail a)) n y z) i =
        A.curryLeft (one z) v := by
      by_cases hz : z%256 = 0
      · simp [step,one,hz,readBit_zero]
      let x := Fin.ofNat n (z%256-1)
      have hx : 1 <<< ((z%256-1)%n) = 2^x.val := by simp [x,Nat.shiftLeft_eq]
      simp only [step,one,ite_eq_right hz,hx,show Nat.beq (z%256) 0 = false by simpa [Bool.eq_false_iff] using hz,
        Bool.cond_false]
      by_cases hy : y.testBit x.val = false
      · have he := (bit_empty _ _).mpr hy
        simp only [he,Nat.beq_refl,Bool.cond_true]
        exact ih (h.next _ hy) (tail a)
      · have he := mt (bit_empty _ _).mp hy
        simp only [show Nat.beq (y &&& 2^x.val) 0 = false by simpa [Bool.eq_false_iff] using he,Bool.cond_false]
        rw [readBit_zero,h.vanish x hy]
        rfl
    have hc : transform g ∘ slot (p+1) n a =
        Fin.cons (transform g (Fin.ofNat n a.log2)) v := by
      funext j; cases j using Fin.cases <;> rfl
    rw [go,hc,readBit_xor,readBit_xor,hs,hs,hs]
    change _ = A.curryLeft (transform g (Fin.ofNat n a.log2)) v
    simp only [transform,map_add,add_apply]
    rfl

end
end TR31.Binary
