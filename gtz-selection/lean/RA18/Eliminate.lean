module
public import RA18.PenaltyDefs
@[expose] public section
/-! Finite monomial reduction at a stationary point of a regularized
polynomial problem. Entries are integer polynomials in one variable. -/
open Finset Polynomial Matrix
noncomputable section
namespace RA18.Penalty
variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}
abbrev Expr (ι : Type) := MvPolynomial ι ℤ
abbrev Box (ι : Type) (d : ℕ) := ι → Fin d
abbrev Row (ι : Type) (d : ℕ) := Box ι d → ℤ[X]

def deg (p : Expr ι) : ℕ := p.support.sup fun k => ∑ i, k i

def exponent (g p : Expr ι) :=
  (univ.sup fun i => max (deg (MvPolynomial.pderiv i g)) (deg (MvPolynomial.pderiv i p))) + 1

omit [DecidableEq ι] in
lemma lt_exp (g p : Expr ι) (i : ι) :
    deg (MvPolynomial.pderiv i g) < exponent g p ∧
    deg (MvPolynomial.pderiv i p) < exponent g p := by
  have h : max (deg (MvPolynomial.pderiv i g)) (deg (MvPolynomial.pderiv i p)) <
      exponent g p := Nat.lt_succ_of_le (le_sup
        (f := fun j => max (deg (MvPolynomial.pderiv j g)) (deg (MvPolynomial.pderiv j p)))
        (mem_univ i))
  exact max_lt_iff.mp h

def ev (t : ℝ) : ℤ[X] →+* ℝ := Polynomial.eval₂RingHom (Int.castRingHom ℝ) t

@[simp] lemma ev_X (t : ℝ) : ev t X = t := Polynomial.eval₂_X _ _
@[simp] lemma ev_C (t : ℝ) (a : ℤ) : ev t (C a) = (a : ℝ) := Polynomial.eval₂_C _ _

def term (z : ι → ℝ) (m : ι → ℕ) := ∏ i, z i ^ m i

omit [DecidableEq ι] in
lemma term_add (z : ι → ℝ) (m k : ι → ℕ) :
    term z (m+k) = term z m * term z k := by
  simp [term,pow_add,Finset.prod_mul_distrib]

omit [DecidableEq ι] in
lemma expansion (p : Expr ι) (z : ι → ℝ) :
    val p z = ∑ k ∈ p.support, (p.coeff k : ℝ) * term z k := by
  rw [val,MvPolynomial.eval₂_eq]
  refine sum_congr rfl fun k _ => ?_
  have h := Finsupp.prod_fintype k (fun i a => z i ^ a) (by simp)
  exact congrArg ((p.coeff k : ℝ) * ·) h

def vector (d : ℕ) (z : ι → ℝ) (b : Box ι d) := term z (fun i => (b i).val)
def reading (t : ℝ) (z : ι → ℝ) (R : Row ι d) :=
  ∑ b, ev t (R b) * vector d z b

def combine (p : Expr ι) (f : (ι → ℕ) → Row ι d) (m : ι → ℕ) : Row ι d :=
  fun b => ∑ k ∈ p.support, C (p.coeff k) * f (m+k) b

lemma reading_combine (p : Expr ι) (f : (ι → ℕ) → Row ι d) (m : ι → ℕ)
    (t a : ℝ) (z : ι → ℝ)
    (h : ∀ k ∈ p.support, reading t z (f (m+k)) = a * term z (m+k)) :
    reading t z (combine p f m) = a * val p z * term z m := by
  unfold reading combine
  simp only [map_sum,Finset.sum_mul,map_mul,ev_C]
  rw [sum_comm,expansion,Finset.mul_sum,Finset.sum_mul]
  refine sum_congr rfl fun k hk => ?_
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum]
  rw [show (∑ b, ev t (f (m+k) b) * vector d z b) = _ from h k hk,term_add]
  ring

def residual (m : ι → ℕ) (i : ι) (d : ℕ) := m - Pi.single i d

lemma residual_term (m : ι → ℕ) (i : ι) (hi : d ≤ m i) (z : ι → ℝ) :
    term z (residual m i d) * z i ^ d = term z m := by
  have hh : residual m i d + Pi.single i d = m := by
    ext j
    by_cases h : j=i
    · subst j; simp [residual,hi,Nat.sub_add_cancel]
    simp [residual,h]
  have hs : term z (Pi.single i d) = z i ^ d := by
    rw [term,prod_eq_single i]
    · simp
    · intro j _ h
      simp [h]
    simp
  rw [← hs,← term_add,hh]

lemma residual_size (m : ι → ℕ) (i : ι) (hi : d ≤ m i) :
    (∑ j, residual m i d j) + d = ∑ j, m j := by
  have H : ∀ j, residual m i d j + (Pi.single i d : ι → ℕ) j = m j := by
    intro j
    by_cases h : j=i
    · subst j; simp [residual,hi,Nat.sub_add_cancel]
    simp [residual,h]
  have e := sum_congr (s₁ := univ) (s₂ := univ) rfl (fun j _ => H j)
  rw [Finset.sum_add_distrib] at e
  simpa [Pi.single_apply] using e

def atom (d : ℕ) (m : ι → ℕ) : Row ι d :=
  fun b => if (fun i => (b i).val) = m then 1 else 0

lemma read_atom (t : ℝ) (z : ι → ℝ) (m : ι → ℕ) (h : ¬ ∃ i, d ≤ m i) :
    reading t z (atom d m) = term z m := by
  push Not at h
  let b : Box ι d := fun i => ⟨m i,h i⟩
  rw [reading,sum_eq_single b]
  · simp [atom,b,vector]
  · intro c _ hc
    have hne : (fun i => (c i).val) ≠ m := by
      intro he
      exact hc (funext fun i => Fin.ext (congrFun he i))
    simp [atom,hne]
  simp

/-- Extra steps at an already reduced monomial still multiply it by X². -/
def reduceRow (g p : Expr ι) (d : ℕ) : ℕ → (ι → ℕ) → Row ι d
  | 0,m => atom d m
  | l+1,m =>
    if h : ∃ i, d ≤ m i then
      let i := Classical.choose h
      let u := residual m i d
      fun b => X * combine (MvPolynomial.pderiv i g) (reduceRow g p d l) u b -
              combine (MvPolynomial.pderiv i p) (reduceRow g p d l) u b
    else fun b => X ^ (2*(l+1)) * atom d m b

omit [DecidableEq ι] in
lemma deg_ge (q : Expr ι) {k : ι →₀ ℕ} (hk : k ∈ q.support) :
    ∑ j, k j ≤ deg q :=
  le_sup (f := fun v : ι →₀ ℕ => ∑ j, v j) hk

lemma read_step (t : ℝ) (z : ι → ℝ) (U V : Row ι d) :
    reading t z (fun b => X * U b - V b) = t * reading t z U - reading t z V := by
  simp only [reading,map_sub,map_mul,ev_X,sub_mul,mul_assoc,sum_sub_distrib,mul_sum]

lemma read_reduce (g p : Expr ι) (hd : d = exponent g p) (z : ι → ℝ) (t : ℝ)
    (eq : ∀ i, t^2 * z i ^ d = t * val (MvPolynomial.pderiv i g) z -
        val (MvPolynomial.pderiv i p) z)
    (l : ℕ) (m : ι → ℕ) (hm : ∑ i, m i ≤ l) :
    reading t z (reduceRow g p d l m) = t ^ (2*l) * term z m := by
  induction l generalizing m with
  | zero =>
    have h : ¬ ∃ i, d ≤ m i := by
      rintro ⟨i,hi⟩
      have hh := single_le_sum (f := m) (fun j _ => Nat.zero_le _) (mem_univ i)
      have hz : 0 < d := by rw [hd,exponent]; omega
      omega
    simp only [reduceRow,read_atom t z m h,mul_zero,pow_zero,one_mul]
  | succ l ih =>
    rw [reduceRow]
    split
    next h =>
      let i := Classical.choose h
      have hi : d ≤ m i := Classical.choose_spec h
      let u := residual m i d
      have hu : (∑ j, u j) + d = ∑ j, m j := residual_size m i hi
      have hc (q : Expr ι) (hq : deg q < d) :
          reading t z (combine q (reduceRow g p d l) u) =
            t^(2*l) * val q z * term z u := by
        apply reading_combine
        intro k hk
        apply ih
        simp only [Pi.add_apply,Finset.sum_add_distrib]
        have hh := deg_ge q hk
        omega
      have hgi := lt_exp g p i
      rw [← hd] at hgi
      rw [read_step,hc _ hgi.1,hc _ hgi.2]
      calc
        _ = t^(2*l) * term z u * (t * val (MvPolynomial.pderiv i g) z -
            val (MvPolynomial.pderiv i p) z) := by ring
        _ = _ := by
          rw [← eq i,← residual_term m i hi z]
          dsimp only [u]
          ring
    next h =>
      rw [← read_atom t z m h]
      simp only [reading,map_mul,map_pow,ev_X,mul_assoc,mul_sum]

def fuel (g : Expr ι) (d : ℕ) := Fintype.card ι * d + deg g

def table (g p : Expr ι) (d : ℕ) : Matrix (Box ι d) (Box ι d) ℤ[X] :=
  Matrix.of fun b => combine g (reduceRow g p d (fuel g d)) (fun i => (b i).val)

theorem table_eval (g p : Expr ι) (hd : d = exponent g p) (z : ι → ℝ) (t : ℝ)
    (eq : ∀ i, t^2 * z i ^ d = t * val (MvPolynomial.pderiv i g) z -
        val (MvPolynomial.pderiv i p) z) :
    ((table g p d).map (ev t)) *ᵥ vector d z =
      (t^(2 * fuel g d) * val g z) • vector d z := by
  ext b
  change reading t z (combine g (reduceRow g p d (fuel g d)) (fun i => (b i).val)) =
    t^(2*fuel g d) * val g z * term z (fun i => (b i).val)
  apply reading_combine
  intro k hk
  apply read_reduce g p hd z t eq
  simp only [Pi.add_apply,Finset.sum_add_distrib]
  apply Nat.add_le_add _ (deg_ge g hk)
  calc
    _ ≤ ∑ _ : ι, d := sum_le_sum fun i _ => (b i).isLt.le
    _ = _ := by simp

#print axioms table_eval


end RA18.Penalty
