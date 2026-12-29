module
public import FR09.CrossSystem
public import FR09.OrbitCheck
import Mathlib.Tactic

/-!
# Integer checks for products of two Paley schemes

The parameters m,n are the actual field orders. The nine labels use row-major
order. The weighted readouts have denominators D² and D²E. The Jacobian calculation combines transposed terms before evaluating
the eight directions. Factors with zero coefficients are skipped.
-/
@[expose] public section
namespace FR09.Cross

structure Input where
  m : ℕ
  n : ℕ
  D : ℕ
  E : ℕ
  ar : ℕ → ℤ
  ai : ℕ → ℤ
  br : ℕ → ℤ
  bi : ℕ → ℤ
  A : ℕ → ℕ → ℤ
  B : ℕ → ℕ → ℤ

namespace Input
open Orbit (part)
open Orbit.Input (zsum prodPart jacPart)

def num (i : Idx) : ℕ := 3*i.1.val + i.2.val

def weighted (m n : ℕ) (t : Idx) (f : ℕ → ℕ → ℤ) : ℤ :=
  zsum (fun x => zsum (fun y =>
    let w := weight m n t (pos x) (pos y)
    if w == 0 then 0 else (w : ℤ) * f x y) 9) 9

def residue (v : Input) (i : ℕ) : ℤ :=
  weighted v.m v.n (shift v.m v.n i) (fun x y =>
    prodPart (imag v.m v.n i) (v.ar x) (v.ai x) (v.ar y) (v.ai y) +
    prodPart (imag v.m v.n i) (v.br x) (v.bi x) (v.br y) (v.bi y))

-- Collect the coefficient of each x before multiplying by an active
-- direction. This factor is independent of l, so its reduction can be shared.
def times (x y : ℤ) := if x == 0 then 0 else x*y

private theorem times_eq (x y : ℤ) : times x y = x*y := by
  by_cases h : x = 0 <;> simp [times,h]

def coeff (c : Bool) (r t : ℕ → ℤ) (x y : ℕ) : ℤ :=
  if c then r x*r y + t x*t y else r x*t y - t x*r y

def diff (m n : ℕ) (s : Idx) (c : Bool) (x y : ℕ) : ℤ :=
  let w : ℤ := weight m n s (pos x) (pos y)
  let u : ℤ := weight m n s (pos y) (pos x)
  if c then w-u else w+u

def factor (m n : ℕ) (s : Idx) (c : Bool) (r t : ℕ → ℤ) (x : ℕ) : ℤ :=
  zsum (fun y => times (diff m n s c x y) (coeff c r t x y)) 9

def jacOne (m n : ℕ) (s : Idx) (c : Bool) (r t : ℕ → ℤ) (A : ℕ → ℕ → ℤ) (l : ℕ) :=
  2 * zsum (fun x => times (A x l) (factor m n s c r t x)) 9

def jacNumer (v : Input) (i l : ℕ) : ℤ :=
  let s := shift v.m v.n i
  let c := imag v.m v.n i
  jacOne v.m v.n s c v.ar v.ai v.A l + jacOne v.m v.n s c v.br v.bi v.B l

def jacError (v : Input) (i l : ℕ) : ℤ :=
  v.jacNumer i l - (if i == l then (v.D*v.D*v.E : ℕ) else 0 : ℤ)

def anchorTest (v : Input) (j : ℕ) : Bool :=
  let x := j
  let y := num (opp v.m v.n (pos j))
  let DD : ℤ := ↑(v.D*v.D)
  (if j == 0 then v.ar x == 0 && v.ai x == 0
   else v.ar x * v.ar x + v.ai x * v.ai x == DD) &&
  (v.ar y == v.ar x && v.ai y == -v.ai x) &&
  (v.br x * v.br x + v.bi x * v.bi x == DD)

def directionTest (v : Input) (j l : ℕ) : Bool :=
  let x := j
  let y := num (opp v.m v.n (pos j))
  (v.A y l == -v.A x l) &&
    decide ((v.A x l).natAbs ≤ 100*v.E) && decide ((v.B x l).natAbs ≤ 100*v.E)

def readoutTest (v : Input) (i : ℕ) : Bool :=
  decide ((v.residue i).natAbs * 10^21 ≤ v.D*v.D) &&
    Bits.check 8 (fun l => decide ((v.jacError i l).natAbs * 10^4 ≤ v.D*v.D*v.E))

def readyOK (v : Input) : Bool :=
  (decide (0 < v.D) && decide (0 < v.E)) &&
    (Bits.check 9 v.anchorTest && Bits.check 9 (fun j => Bits.check 8 (v.directionTest j))) &&
    Bits.check 8 v.readoutTest

noncomputable section

def a (v : Input) (i : Idx) : ℂ :=
  ((v.ar (num i) : ℂ) + (v.ai (num i) : ℂ) * Complex.I) / v.D
def b (v : Input) (i : Idx) : ℂ :=
  ((v.br (num i) : ℂ) + (v.bi (num i) : ℂ) * Complex.I) / v.D
def AA (v : Input) (i : Idx) (l : Fin 8) : ℝ := (v.A (num i) l.val : ℝ) / v.E
def BB (v : Input) (i : Idx) (l : Fin 8) : ℝ := (v.B (num i) l.val : ℝ) / v.E

private theorem num_lt (i : Idx) : num i < 9 := by unfold num; omega

private theorem num_pos (i : ℕ) (hi : i < 9) : num (pos i) = i := by
  simp only [num, pos]
  omega

private theorem pos_num (i : Idx) : pos (num i) = i := by
  apply Prod.ext <;> apply Fin.ext <;> simp only [num,pos] <;> omega

private theorem num_eq_zero (i : Idx) : num i = 0 ↔ i = 0 := by
  constructor
  · intro h
    rw [← pos_num i, h]
    rfl
  · rintro rfl
    rfl

private def frac (r t : ℤ) (D : ℕ) : ℂ := ((r : ℂ) + (t : ℂ)*Complex.I)/D

private theorem prod_scale (D : ℕ) (m : Bool) (r t s u : ℤ) :
    part m (frac r t D * star (frac s u D)) = (prodPart m r t s u : ℝ) / ↑(D*D) := by
  cases m <;> simp [part, frac, prodPart] <;> ring

private theorem jac_scale (D E : ℕ) (m : Bool) (r t s u a b : ℤ) :
    part m (frac r t D * star (frac s u D) *
      (2*Complex.I * (↑((a:ℝ)/E - (b:ℝ)/E) : ℂ))) =
    (jacPart m r t s u a b : ℝ) / ↑(D*D*E) := by
  cases m <;> simp [part, frac, jacPart] <;> ring

private theorem frac_norm {D : ℕ} {r t : ℤ} (hd : 0 < D)
    (h : r*r+t*t = ↑(D*D : ℕ)) : ‖frac r t D‖ = 1 := by
  have hD : 0 < (D : ℝ) := by exact_mod_cast hd
  have hs : (r:ℝ)*r+t*t = (D:ℝ)*D := by exact_mod_cast h
  rw [frac,norm_div,Complex.norm_natCast,Complex.norm_def,Complex.normSq_apply]
  simp [hs, Real.sqrt_mul_self hD.le, hD.ne']

private theorem part_add (m : Bool) (x y : ℂ) :
    part m (x+y) = part m x + part m y := by cases m <;> simp [part]

private theorem part_sum {α : Type} (S : Finset α) (f : α → ℂ) (m : Bool) :
    part m (∑ j ∈ S, f j) = ∑ j ∈ S, part m (f j) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [part]
  | @insert i S hi ih => rw [Finset.sum_insert hi, part_add, ih, Finset.sum_insert hi]

private theorem zsum_range (f : ℕ → ℤ) (n : ℕ) : zsum f n = ∑ j ∈ Finset.range n, f j := by
  induction n with
  | zero => simp [zsum]
  | succ n ih => rw [zsum, ih, Finset.sum_range_succ]

private theorem zsum_idx (f : ℕ → ℤ) : zsum f 9 = ∑ j : Idx, f (num j) := by
  let e : Idx ≃ Fin 9 :=
    ⟨fun x => ⟨num x,num_lt x⟩, fun i => pos i.val,
      pos_num, fun i => Fin.ext (num_pos i.val i.isLt)⟩
  rw [zsum_range, ← Fin.sum_univ_eq_sum_range]
  exact (Fintype.sum_equiv e (fun x => f (num x)) (fun i => f i.val) (fun _ => rfl)).symm

private theorem jacOne_eq (m n : ℕ) (s : Idx) (c : Bool) (r t : ℕ → ℤ)
    (A : ℕ → ℕ → ℤ) (l : ℕ) :
    jacOne m n s c r t A l = weighted m n s
      (fun x y => jacPart c (r x) (t x) (r y) (t y) (A x l) (A y l)) := by
  let f (x y : Idx) := (weight m n s x y : ℤ) * coeff c r t (num x) (num y) * A (num y) l * 2
  let g (x y : Idx) := (weight m n s x y : ℤ) * coeff c r t (num x) (num y) * A (num x) l * 2
  calc
    _ = ∑ x, ∑ y, (g x y - f y x) := by
      simp only [jacOne,factor,times_eq,zsum_idx,Finset.mul_sum,diff,pos_num]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      cases c <;> simp [g,f,coeff] <;> ring
    _ = ∑ x, ∑ y, (g x y - f x y) := by
      simp only [Finset.sum_sub_distrib]
      rw [Finset.sum_comm (f := f)]
    _ = _ := by
      simp only [weighted,zsum_idx,pos_num]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      by_cases h : weight m n s x y = 0
      · simp [g,f,h]
      · simp only [g,f,beq_iff_eq,h,ite_false,jacPart,coeff]
        ring

private theorem weighted_add (m n : ℕ) (s : Idx) (f g : ℕ → ℕ → ℤ) :
    weighted m n s f + weighted m n s g = weighted m n s (fun x y => f x y + g x y) := by
  simp only [weighted,zsum_idx,pos_num,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  by_cases h : weight m n s x y = 0 <;> simp [h,mul_add]

private theorem part_nat_mul (b : Bool) (w : ℕ) (z : ℂ) :
    part b (w * z) = w * part b z := by cases b <;> simp [part]

private theorem sum_bridge (m n : ℕ) (t : Idx) (f : ℕ → ℕ → ℤ) (z : Idx → Idx → ℂ)
    (b : Bool) (w : ℕ) (h : ∀ x y, part b (z x y) = (f (num x) (num y) : ℝ) / w) :
    part b (∑ x, ∑ y, (weight m n t x y : ℂ) * z x y) =
      (weighted m n t f : ℝ) / w := by
  simp only [weighted, part_sum, zsum_idx, pos_num, Int.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [part_nat_mul, h, ← mul_div_assoc]
  by_cases hw : weight m n t x y = 0 <;> simp [hw]

private theorem abs_cast (x : ℤ) : |(x:ℝ)| = (x.natAbs:ℝ) := by
  rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]

private theorem frac_bound {x : ℤ} {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hx : x.natAbs * m ≤ n) : |(x:ℝ) / n| ≤ 1 / (m:ℝ) := by
  rw [abs_div,abs_cast,abs_of_nonneg (Nat.cast_nonneg _)]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  rw [one_mul]
  exact_mod_cast hx

private theorem dir_bound {x : ℤ} {E : ℕ} (he : 0 < E)
    (hx : x.natAbs ≤ 100*E) : |(x:ℝ)/E| ≤ 100 := by
  rw [abs_div,abs_cast,abs_of_nonneg (Nat.cast_nonneg _)]
  apply (div_le_iff₀ (by positivity)).mpr
  exact_mod_cast hx

variable (v : Input)

private theorem anchors (hd : 0 < v.D) (h : Bits.check 9 v.anchorTest) :
    Good v.m v.n v.a v.b := by
  have hh (j : Idx) := Bits.checked h (num j) (num_lt j)
  simp only [anchorTest, Bool.and_eq_true, beq_iff_eq, pos_num, num_eq_zero] at hh
  constructor
  · have h₀ := (hh 0).1.1
    simp at h₀
    simp [a,h₀]
  · intro j
    obtain ⟨hr,hi⟩ := (hh j).1.2
    simp [a,hr,hi]
  · intro j hj
    have h₁ := (hh j).1.1
    simp only [hj, ite_false, beq_iff_eq] at h₁
    exact frac_norm hd h₁
  · intro j
    exact frac_norm hd (hh j).2

private theorem directions (he : 0 < v.E)
    (h : Bits.check 9 (fun j => Bits.check 8 (v.directionTest j))) :
    (∀ j l, v.AA (opp v.m v.n j) l = - v.AA j l) ∧
    (∀ j l, |v.AA j l| ≤ 100) ∧ (∀ j l, |v.BB j l| ≤ 100) := by
  have hh (j : Idx) (l : Fin 8) :=
    Bits.checked (Bits.checked h (num j) (num_lt j)) l.val l.isLt
  simp only [directionTest, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, pos_num] at hh
  refine ⟨?_,fun j l => dir_bound he (hh j l).1.2, fun j l => dir_bound he (hh j l).2⟩
  intro j l
  simp [AA,(hh j l).1.1,neg_div]

theorem residue_eq (i : Fin 8) :
    part (imag v.m v.n i.val) (total v.m v.n v.a v.b (shift v.m v.n i.val)) =
      (v.residue i.val : ℝ) / ↑(v.D*v.D) := by
  unfold residue total
  apply sum_bridge
  intro j k
  rw [part_add, Int.cast_add, add_div]
  exact congrArg₂ (· + ·) (prod_scale ..) (prod_scale ..)

theorem jacNumer_eq (i l : Fin 8) :
    part (imag v.m v.n i.val) (deriv v.m v.n v.a v.AA (shift v.m v.n i.val) l +
        deriv v.m v.n v.b v.BB (shift v.m v.n i.val) l) =
      (v.jacNumer i.val l.val : ℝ) / ↑(v.D*v.D*v.E) := by
  unfold jacNumer deriv
  simp only [jacOne_eq, weighted_add]
  simp only [← Finset.sum_add_distrib, ← mul_add]
  apply sum_bridge
  intro j k
  rw [part_add, Int.cast_add, add_div]
  exact congrArg₂ (· + ·) (jac_scale ..) (jac_scale ..)

theorem jacError_eq (hd : 0 < v.D) (he : 0 < v.E) (i l : Fin 8) :
    part (imag v.m v.n i.val) (deriv v.m v.n v.a v.AA (shift v.m v.n i.val) l + deriv v.m v.n v.b v.BB (shift v.m v.n i.val) l) -
      (if i = l then 1 else 0) = (v.jacError i.val l.val : ℝ) / ↑(v.D*v.D*v.E) := by
  rw [v.jacNumer_eq, jacError, Int.cast_sub, sub_div]
  by_cases hil : i = l
  · subst l
    simp [show (v.D:ℝ) ≠ 0 by positivity, show (v.E:ℝ) ≠ 0 by positivity]
  · have hne : i.val ≠ l.val := mt Fin.ext hil
    simp [hil,hne]

theorem ready (h : v.readyOK) : Ready v.m v.n v.a v.b v.AA v.BB := by
  simp only [readyOK,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hd,he⟩,ha,hm⟩,hr⟩ := h
  obtain ⟨hneg,hA,hB⟩ := v.directions he hm
  refine ⟨v.anchors hd ha,hneg,hA,hB,?_,?_⟩
  · intro i
    have hi := Bits.checked hr i.val i.isLt
    rw [readoutTest,Bool.and_eq_true,decide_eq_true_eq] at hi
    rw [v.residue_eq]
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using
      frac_bound (by positivity : 0 < v.D*v.D) (by decide : 0 < (10:ℕ)^21) hi.1
  · intro i l
    have hi := Bits.checked hr i.val i.isLt
    rw [readoutTest,Bool.and_eq_true] at hi
    have hil := Bits.checked hi.2 l.val l.isLt
    rw [decide_eq_true_eq] at hil
    rw [v.jacError_eq hd he]
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using
      frac_bound (by positivity : 0 < v.D*v.D*v.E) (by decide : 0 < (10:ℕ)^4) hil

#print axioms ready
end
end Input
end FR09.Cross
