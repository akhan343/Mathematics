module

public import MF31.FiveGap
import Mathlib.Algebra.Polynomial.Inductions

/-! A small checker for homogeneous polynomial identities.

Each coordinate is recovered by exact integer evaluation at an argument
larger than every coefficient of the corresponding univariate polynomial.
The remaining small grid is sufficient by interpolation. -/

@[expose] public section
namespace MF31.Circ.Code
open Polynomial
set_option maxHeartbeats 1200000
set_option maxRecDepth 8000

inductive Form where
  | var (i : Fin 5)
  | num (n : ℕ)
  | plus (x y : Form)
  | minus (x y : Form)
  | times (x y : Form)

namespace Form
instance : Add Form := ⟨plus⟩
instance : Sub Form := ⟨minus⟩
instance : Mul Form := ⟨times⟩
instance (n : ℕ) : OfNat Form n := ⟨num n⟩

def ev {R : Type} [CommRing R] (v : Fin 5 → R) : Form → R
  | var i => v i
  | num n => n
  | plus x y => ev v x + ev v y
  | minus x y => ev v x - ev v y
  | times x y => ev v x * ev v y

def deg : Form → ℕ
  | var _ => 1
  | num _ => 0
  | plus x y | minus x y => max x.deg y.deg
  | times x y => x.deg + y.deg

def hom : Form → Bool
  | var _ | num _ => true
  | plus x y | minus x y => x.hom && y.hom && (x.deg == y.deg)
  | times x y => x.hom && y.hom

def ht : Form → ℕ
  | var _ => 1
  | num n => n
  | plus x y | minus x y => x.ht + y.ht
  | times x y => (x.deg + y.deg + 1) * (x.ht * y.ht)

theorem scale (F : Form) (h : F.hom = true) (v : Fin 5 → ℝ) (t : ℝ) :
    ev (fun i => t*v i) F = t^F.deg * ev v F := by
  induction F with
  | var i => simp [ev, deg]
  | num n => simp [ev, deg]
  | plus x y hx hy =>
    simp [hom] at h
    rw [ev, ev, deg, hx h.1.1, hy h.1.2, h.2, max_self, mul_add]
  | minus x y hx hy =>
    simp [hom] at h
    rw [ev, ev, deg, hx h.1.1, hy h.1.2, h.2, max_self, mul_sub]
  | times x y hx hy =>
    simp [hom] at h
    rw [ev, ev, deg, hx h.1, hy h.2, pow_add]
    ring

theorem cast_ev (F : Form) (v : Fin 5 → ℤ) :
    ev (fun i => (v i : ℝ)) F = (ev v F : ℤ) := by
  induction F <;> simp_all [ev]

theorem degree_ev {R : Type} [CommRing R] (F : Form)
    (v : Fin 5 → R[X]) (h : ∀ i, (v i).natDegree ≤ 1) :
    (ev v F).natDegree ≤ F.deg := by
  induction F with
  | var i => exact h i
  | num n => simp [ev, deg]
  | plus x y hx hy => exact (natDegree_add_le _ _).trans (max_le_max hx hy)
  | minus x y hx hy => exact (natDegree_sub_le _ _).trans (max_le_max hx hy)
  | times x y hx hy => exact natDegree_mul_le.trans (Nat.add_le_add hx hy)

theorem eval_ev {R : Type} [CommRing R] (F : Form)
    (v : Fin 5 → R[X]) (t : R) :
    eval t (ev v F) = ev (fun i => eval t (v i)) F := by
  induction F <;> simp_all [ev]

theorem coeff_ev (F : Form) (v : Fin 5 → ℤ[X]) (h : ∀ i, (v i).natDegree ≤ 1)
    (m : ℤ) (hm : 1 ≤ m) (h' : ∀ i n, |(v i).coeff n| ≤ m) (n : ℕ) :
    |(ev v F).coeff n| ≤ F.ht * m^F.deg := by
  induction F generalizing n with
  | var i => simpa [ev, deg, ht] using h' i n
  | num k =>
    rw [ev, deg, ht, ← map_natCast (C : ℤ →+* ℤ[X]), coeff_C]
    split <;> simp
  | plus x y hx hy =>
    rw [ev, deg, ht, coeff_add, Nat.cast_add, add_mul]
    refine (abs_add_le _ _).trans (add_le_add ((hx n).trans ?_) ((hy n).trans ?_))
    · exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hm (le_max_left _ _)) (by positivity)
    · exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hm (le_max_right _ _)) (by positivity)
  | minus x y hx hy =>
    rw [ev, deg, ht, coeff_sub, Nat.cast_add, add_mul]
    refine (abs_sub _ _).trans (add_le_add ((hx n).trans ?_) ((hy n).trans ?_))
    · exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hm (le_max_left _ _)) (by positivity)
    · exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hm (le_max_right _ _)) (by positivity)
  | times x y hx hy =>
    by_cases hn : n ≤ (times x y).deg
    · rw [ev, coeff_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      let u := (x.ht : ℤ)*m^x.deg * ((y.ht : ℤ)*m^y.deg)
      calc
        _ ≤ ∑ _ ∈ Finset.antidiagonal n, u := by
          apply Finset.sum_le_sum
          intro p _
          rw [abs_mul]
          exact mul_le_mul (hx _) (hy _) (abs_nonneg _) (by positivity)
        _ = (↑(n+1) : ℤ)*u := by simp [Finset.Nat.card_antidiagonal]
        _ ≤ (↑(x.deg + y.deg + 1) : ℤ)*u :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.add_le_add_right hn 1)
            (by unfold u; positivity)
        _ = _ := by
          unfold u
          rw [ht, deg, Nat.cast_mul, Nat.cast_mul, pow_add]
          ring
    · rw [coeff_eq_zero_of_natDegree_lt ((degree_ev _ v h).trans_lt (lt_of_not_ge hn)), abs_zero]
      positivity

end Form

private theorem unique_at (p : ℤ[X]) (t : ℤ) (ht : 0 < t)
    (hb : ∀ n, |p.coeff n| < t) (he : eval t p = 0) : p = 0 := by
  suffices ∀ n : ℕ, p.natDegree ≤ n → p = 0 from this _ le_rfl
  intro n
  induction n generalizing p with
  | zero =>
    intro h
    rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero h)] at he ⊢
    simpa using he
  | succ n ih =>
    intro h
    have he' := congrArg (eval t) (divX_mul_X_add p)
    rw [eval_add, eval_mul, eval_X, eval_C, he] at he'
    have hz : p.coeff 0 = 0 := by
      apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (d := t)
      · exact ⟨-eval t p.divX, by linarith⟩
      · apply (Int.ofNat_lt).mp
        simpa [abs_of_pos ht] using hb 0
    have hq := ih p.divX (fun k => by simpa [coeff_divX] using hb (k+1))
      ((mul_eq_zero.mp (show eval t p.divX * t = 0 by simpa [hz] using he')).resolve_right ht.ne')
      (by rw [natDegree_divX_eq_natDegree_tsub_one]; omega)
    simpa [hq, hz] using (divX_mul_X_add p).symm

open Form

private theorem axis {R : Type} [CommRing R] (F : Form) (k : Fin 5)
    (v : R → Fin 5 → R) (hv : ∀ x i, v x i = if i = k then x else v 0 i)
    (x : R) :
    eval x (ev (fun i => if i = k then X else C (v 0 i)) F) = ev (v x) F := by
  rw [eval_ev]
  congr 1
  funext i
  rw [hv x i]
  split <;> simp

private theorem axis_deg {R : Type} [CommRing R] (k : Fin 5)
    (v : R → Fin 5 → R) (i : Fin 5) :
    (if i = k then X else C (v 0 i)).natDegree ≤ 1 := by
  split
  · exact natDegree_X_le
  · simp

private theorem spreadI (F : Form) (hd : F.deg = 14) (k : Fin 5)
    (v : ℤ → Fin 5 → ℤ) (hv : ∀ x i, v x i = if i = k then x else v 0 i)
    (m t : ℤ) (hm : 1 ≤ m) (h : ∀ i, |v 0 i| ≤ m)
    (ht : F.ht * m^14 < t) (he : ev (v t) F = 0) (x : ℤ) :
    ev (v x) F = 0 := by
  have hval (i : Fin 5) (n : ℕ) :
      |(if i = k then X else C (v 0 i)).coeff n| ≤ m := by
    split
    · rw [coeff_X]
      split <;> simp <;> omega
    · rw [coeff_C]
      split
      · exact h i
      · simp; omega
  rw [← axis F k v hv] at he ⊢
  have hp := unique_at _ t (by exact lt_of_le_of_lt (by positivity) ht)
    (fun n => (coeff_ev F _ (axis_deg k v) m hm hval n).trans_lt (by rwa [hd])) he
  rw [hp, eval_zero]

private theorem spreadR (F : Form) (hd : F.deg = 14) (k : Fin 5)
    (v : ℝ → Fin 5 → ℝ) (hv : ∀ x i, v x i = if i = k then x else v 0 i)
    (he : ∀ i : Fin 15, ev (v i.val) F = 0) (x : ℝ) : ev (v x) F = 0 := by
  have hi : Function.Injective (fun i : Fin 15 => (i.val : ℝ)) := by
    intro i j hij
    change (i.val : ℝ) = j.val at hij
    exact Fin.ext (by exact_mod_cast hij)
  have hp := eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hi
    (fun i => (axis F k v hv i.val).trans (he i)) (by
      rw [Fintype.card_fin]
      exact (degree_ev F _ (axis_deg k v)).trans_lt (by rw [hd]; decide))
  rw [← axis F k v hv, hp, eval_zero]

def sample (B : ℤ) : Fin 5 → ℤ := ![1, B, B^15, (B^15)^15, ((B^15)^15)^15]

private theorem grid (F : Form) (hd : F.deg = 14)
    (B : ℤ) (hB : 16 ≤ B) (hHt : F.ht * (16:ℤ)^14 < B)
    (he : ev (sample B) F = 0) (b c d e : Fin 15) :
    ev ![(1:ℤ), b.val, c.val, d.val, e.val] F = 0 := by
  have incr (x : ℤ) (hx : 1 ≤ x) : x ≤ x^15 := by
    simpa using (pow_le_pow_right₀ hx (by decide : 1 ≤ 15))
  have hB0 : 0 < B := by omega
  have h1 := incr B (by omega)
  have h2 := incr (B^15) (by omega)
  have hh (m : ℤ) (hm : B ≤ m) : F.ht * m^14 < m^15 := by
    have h' : (F.ht : ℤ) < m := by
      refine lt_of_le_of_lt ?_ (hHt.trans_le hm)
      exact le_mul_of_one_le_right (by positivity) (by norm_num)
    rw [show (15 : ℕ) = 14+1 from rfl, pow_succ m 14, mul_comm (m^14)]
    exact mul_lt_mul_of_pos_right h' (pow_pos (by omega) _)
  have he := spreadI F hd 4 (fun x => ![(1:ℤ), B, B^15, (B^15)^15, x])
    (by intro x i; fin_cases i <;> simp)
    ((B^15)^15) (((B^15)^15)^15) (by omega)
    (by intro i; fin_cases i <;> simp [abs_of_pos hB0] <;> omega)
    (hh _ (by omega)) he e.val
  have hd0 := spreadI F hd 3 (fun x => ![(1:ℤ), B, B^15, x, e.val])
    (by intro x i; fin_cases i <;> simp)
    (B^15) ((B^15)^15) (by omega)
    (by intro i; fin_cases i <;> simp [abs_of_pos hB0] <;> omega)
    (hh _ (by omega)) he d.val
  have hc := spreadI F hd 2 (fun x => ![(1:ℤ), B, x, d.val, e.val])
    (by intro x i; fin_cases i <;> simp)
    (B) (B^15) (by omega)
    (by intro i; fin_cases i <;> simp [abs_of_pos hB0] <;> omega)
    (hh _ (by omega)) hd0 c.val
  have hb := spreadI F hd 1 (fun x => ![(1:ℤ), x, c.val, d.val, e.val])
    (by intro x i; fin_cases i <;> simp)
    16 B (by omega)
    (by intro i; fin_cases i <;> simp <;> omega)
    hHt hc b.val
  exact hb

/-- Exact Kronecker substitution for the indicated five-variable homogeneous degree. -/
theorem prove_zero (F : Form) (hd : F.deg = 14) (hh : F.hom = true)
    (B : ℤ) (hB : 16 ≤ B) (hHt : F.ht * (16:ℤ)^14 < B)
    (he : ev (sample B) F = 0) (a b c d e : ℝ) (ha : 0 < a) :
    ev ![a,b,c,d,e] F = 0 := by
  have H (b c d e : Fin 15) : ev ![(1:ℝ), b.val, c.val, d.val, e.val] F = 0 := by
    have hg := grid F hd B hB hHt he b c d e
    have ht := (cast_ev F ![(1:ℤ), b.val, c.val, d.val, e.val]).trans
      (show ((ev ![(1:ℤ), b.val, c.val, d.val, e.val] F : ℤ) : ℝ) = 0 by rw [hg]; simp)
    refine Eq.trans ?_ ht
    congr 1
    funext i
    fin_cases i <;> simp
  let v : Fin 5 → ℝ := ![1, b/a, c/a, d/a, e/a]
  have hv : ev v F = 0 := by
    refine spreadR F hd 1 (fun x => ![(1:ℝ), x, c/a, d/a, e/a])
      (by intro x i; fin_cases i <;> simp) ?_ (b/a)
    intro b'
    refine spreadR F hd 2 (fun x => ![(1:ℝ), b'.val, x, d/a, e/a])
      (by intro x i; fin_cases i <;> simp) ?_ (c/a)
    intro c'
    refine spreadR F hd 3 (fun x => ![(1:ℝ), b'.val, c'.val, x, e/a])
      (by intro x i; fin_cases i <;> simp) ?_ (d/a)
    intro d'
    refine spreadR F hd 4 (fun x => ![(1:ℝ), b'.val, c'.val, d'.val, x])
      (by intro x i; fin_cases i <;> simp) ?_ (e/a)
    intro e'
    exact H b' c' d' e'
  have heq : ![a,b,c,d,e] = fun i => a * v i := by
    funext i
    fin_cases i <;> simp [v, mul_div_cancel₀ _ ha.ne']
  rw [heq, scale F hh, hv, mul_zero]

end MF31.Circ.Code
