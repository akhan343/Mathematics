module
public import SP03.TripleMirror
public import SP03.TripleIndependent

/-! Checking univariate identities at algebraic points in characteristic 1009.
A polynomial with natural coefficients is stored by its value at 2^96 and
the sum of its coefficients. The latter is checked before extracting digits. -/
@[expose] public section
noncomputable section
namespace SP03.Triple.FourSplit.FlowOrbit
open Polynomial

abbrev radix := 2^96
structure Code where
  value : ℕ
  mass : ℕ

def num (a : ℕ) : Code := ⟨a,a⟩
def letter : Code := ⟨radix,1⟩
instance : Zero Code := ⟨num 0⟩
instance : One Code := ⟨num 1⟩
instance : Add Code := ⟨fun a b => ⟨a.value+b.value,a.mass+b.mass⟩⟩
instance : Mul Code := ⟨fun a b => ⟨a.value*b.value,a.mass*b.mass⟩⟩
instance : Neg Code := ⟨fun a => num 1008 * a⟩
instance : Sub Code := ⟨fun a b => a + -b⟩

def read : ℕ → ℕ → Code
  | 0, _ => 0
  | n+1, a => num (a%1024) + letter * read n (a/1024)

def test : ℕ → ℕ → Bool
  | 0, a => a == 0
  | n+1, a => a%radix%1009 == 0 && test n (a/radix)

def zeroTest (g : Code) (q : ℕ) (a : Code) : Bool :=
  let u := a + g * read 6 q
  decide (u.mass < radix) && test 12 u.value

variable {K : Type} [Field K] {t u v : K} {a b g : Code}
def val (t : K) : ℕ → ℕ → K
  | 0, _ => 0
  | n+1, a => (↑(a%1024) : K) + t * val t n (a/1024)

def Valid (t : K) (a : Code) (u : K) : Prop :=
  ∃ f : ℕ[X], f.eval radix=a.value ∧ f.eval 1=a.mass ∧ f.eval₂ (Nat.castRingHom K) t=u

theorem Valid.add (ha : Valid t a u) (hb : Valid t b v) : Valid t (a+b) (u+v) := by
  obtain ⟨f,r,s,h⟩ := ha
  obtain ⟨k,p,q,l⟩ := hb
  exact ⟨f+k,by rw [eval_add,r,p];rfl,by rw [eval_add,s,q];rfl,by rw [eval₂_add,h,l]⟩
theorem Valid.mul (ha : Valid t a u) (hb : Valid t b v) : Valid t (a*b) (u*v) := by
  obtain ⟨f,r,s,h⟩ := ha
  obtain ⟨k,p,q,l⟩ := hb
  exact ⟨f*k,by rw [eval_mul,r,p];rfl,by rw [eval_mul,s,q];rfl,by rw [eval₂_mul,h,l]⟩
theorem num_ok (t : K) (n : ℕ) : Valid t (num n) n :=
  ⟨C n,eval_C,eval_C,eval₂_C _ _⟩
theorem zero_ok (t : K) : Valid t 0 0 := ⟨0,eval_zero,eval_zero,eval₂_zero _ _⟩
theorem one_ok (t : K) : Valid t 1 1 := ⟨1,eval_one,eval_one,eval₂_one _ _⟩
theorem letter_ok (t : K) : Valid t letter t := ⟨X,eval_X,eval_X,eval₂_X _ _⟩
variable [CharP K 1009]
theorem Valid.neg (ha : Valid t a u) : Valid t (-a) (-u) := by
  have z : ((1008 : ℕ) : K) = -1 := by
    apply eq_neg_of_add_eq_zero_right
    rw [add_comm,← Nat.cast_succ]
    exact CharP.cast_eq_zero K 1009
  change Valid t (num 1008 * a) _
  simpa only [z,neg_one_mul] using (num_ok t 1008).mul ha
theorem Valid.sub (ha : Valid t a u) (hb : Valid t b v) : Valid t (a-b) (u-v) := by
  rw [sub_eq_add_neg u v]
  exact ha.add hb.neg
omit [CharP K 1009] in
theorem read_ok (t : K) (n a : ℕ) : Valid t (read n a) (val t n a) := by
  induction n generalizing a with
  | zero => exact zero_ok t
  | succ n ih => exact (num_ok t _).add ((letter_ok t).mul (ih _))


omit [CharP K 1009] in
theorem empty_ok (t : K) (f : ℕ[X]) (h : f.eval radix = 0) :
    f.eval₂ (Nat.castRingHom K) t = 0 := by
  induction f using Polynomial.induction_on' with
  | add f g ih jh =>
    rw [eval_add] at h
    rw [eval₂_add,ih (by omega),jh (by omega),add_zero]
  | monomial n c =>
    rw [eval_monomial] at h
    have z := (mul_eq_zero.mp h).resolve_right (pow_ne_zero _ (by decide))
    rw [eval₂_monomial,z,map_zero,zero_mul]

theorem test_ok (t : K) (n : ℕ) (f : ℕ[X]) (bnd : f.eval 1 < radix)
    (h : test n (f.eval radix) = true) : f.eval₂ (Nat.castRingHom K) t = 0 := by
  induction n generalizing f with
  | zero => exact empty_ok t f (by simpa [test] using h)
  | succ n ih =>
    have b := congrArg (eval 1) (X_mul_divX_add f)
    rw [eval_add,eval_mul,eval_X,eval_C,one_mul] at b
    have d := congrArg (eval radix) (X_mul_divX_add f)
    rw [eval_add,eval_mul,eval_X,eval_C] at d
    have sm : f.coeff 0 < radix := by omega
    rw [test,Bool.and_eq_true,beq_iff_eq,←d,Nat.mul_add_mod,Nat.mod_eq_of_lt sm,
      Nat.mul_add_div (by decide : radix > 0),Nat.div_eq_of_lt sm,Nat.add_zero] at h
    have z := (CharP.cast_eq_zero_iff K 1009 _).mpr (Nat.dvd_of_mod_eq_zero h.1)
    change Nat.castRingHom K (f.coeff 0) = 0 at z
    have r := congrArg (eval₂ (Nat.castRingHom K) t) (X_mul_divX_add f)
    rw [eval₂_add,eval₂_mul,eval₂_X,eval₂_C,ih _ (by omega) h.2,z,
      mul_zero,add_zero] at r
    exact r.symm

theorem zeroTest_ok (hg : Valid t g 0) (ha : Valid t a u) {q : ℕ}
    (h : zeroTest g q a = true) : u = 0 := by
  obtain ⟨f,r,s,e⟩ := ha.add (hg.mul (read_ok t 6 q))
  change (decide ((a + g * read 6 q).mass < radix) && test 12 (a + g * read 6 q).value) = true at h
  rw [Bool.and_eq_true,decide_eq_true_iff,←r,←s] at h
  rw [zero_mul,add_zero] at e
  exact e.symm.trans (test_ok t 12 f h.1 h.2)
end SP03.Triple.FourSplit.FlowOrbit

