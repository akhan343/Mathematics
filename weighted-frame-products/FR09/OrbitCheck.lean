module
public import FR09.OrbitData
import Mathlib.Tactic

/-!
# Integer checks for orbit certificates

An anchor has denominator D. Each direction has denominator E. The two
numerators used in the readout tests have denominators D² and D²E respectively.
The tests use natural-number indices and a direct recursive integer sum.
-/
@[expose] public section
namespace FR09.Orbit.Input

def zsum (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n+1 => zsum f n + f n

/-- Component of (r + i t) times the conjugate of (s + i u). -/
def prodPart (imaginary : Bool) (r t s u : ℤ) : ℤ :=
  if imaginary then t*s - r*u else r*s + t*u

/-- The factor 2i in the derivative interchanges components and negates
the new real component. -/
def jacPart (imaginary : Bool) (r t s u a b : ℤ) : ℤ :=
  (if imaginary then r*s + t*u else r*u - t*s) * (a-b) * 2

def residue (v : Input) (i : ℕ) : ℤ :=
  zsum (fun j =>
    let x := v.labels j
    let y := v.labels ((j+v.s i)%v.d)
    prodPart (v.im i) (v.ar x) (v.ai x) (v.ar y) (v.ai y) +
    prodPart (v.im i) (v.br x) (v.bi x) (v.br y) (v.bi y)) v.d

def jacNumer (v : Input) (i l : ℕ) : ℤ :=
  zsum (fun j =>
    let x := v.labels j
    let y := v.labels ((j+v.s i)%v.d)
    jacPart (v.im i) (v.ar x) (v.ai x) (v.ar y) (v.ai y) (v.A x l) (v.A y l) +
    jacPart (v.im i) (v.br x) (v.bi x) (v.br y) (v.bi y) (v.B x l) (v.B y l)) v.d

def jacError (v : Input) (i l : ℕ) : ℤ :=
  v.jacNumer i l - (if i == l then (v.D*v.D*v.E : ℕ) else 0 : ℤ)

def anchorTest (v : Input) (j : ℕ) : Bool :=
  let x := v.labels j
  let y := v.labels ((v.d-j)%v.d)
  let DD : ℤ := ↑(v.D*v.D)
  (if j == 0 then v.ar x == 0 && v.ai x == 0
   else v.ar x * v.ar x + v.ai x * v.ai x == DD) &&
  (v.ar y == v.ar x && v.ai y == -v.ai x) &&
  (v.br x * v.br x + v.bi x * v.bi x == DD)

def directionTest (v : Input) (j l : ℕ) : Bool :=
  let x := v.labels j
  let y := v.labels ((v.d-j)%v.d)
  (v.A y l == -v.A x l) &&
    decide ((v.A x l).natAbs ≤ 100*v.E) && decide ((v.B x l).natAbs ≤ 100*v.E)

def readoutTest (v : Input) (i : ℕ) : Bool :=
  decide ((v.residue i).natAbs * 10^21 ≤ v.D*v.D) &&
    Bits.check v.k (fun l => decide ((v.jacError i l).natAbs * 10^4 ≤ v.D*v.D*v.E))

def readyOK (v : Input) : Bool :=
  (decide (0 < v.D) && decide (0 < v.E)) &&
    (Bits.check v.d v.anchorTest && Bits.check v.d (fun j => Bits.check v.k (v.directionTest j))) &&
    Bits.check v.k v.readoutTest

noncomputable section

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

private theorem sum_bridge {d : ℕ} [NeZero d] (f : ℕ → ℤ) (z : Group d → ℂ)
    (m : Bool) (w : ℕ) (h : ∀ j, part m (z j) = (f j.val : ℝ) / w) :
    part m (∑ j, z j) = (zsum f d : ℝ) / w := by
  let e : Fin d ≃ Group d :=
    ⟨fun i => (i.val : Group d), fun j => ⟨j.val,j.val_lt⟩,
      fun i => Fin.ext (ZMod.val_natCast_of_lt i.isLt), fun j => ZMod.natCast_zmod_val j⟩
  rw [part_sum, zsum_range, ← Fin.sum_univ_eq_sum_range, Int.cast_sum, Finset.sum_div]
  symm
  apply Fintype.sum_equiv e
  intro i
  rw [h]
  dsimp [e]
  rw [ZMod.val_natCast_of_lt i.isLt]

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

variable (v : Input) [NeZero v.d]

private theorem neg_val (j : Group v.d) : (-j).val = (v.d-j.val)%v.d := by
  by_cases hj : j = 0
  · simp [hj]
  let _ : NeZero j := ⟨hj⟩
  rw [ZMod.val_neg_of_ne_zero]
  have h := (ZMod.val_eq_zero j).not.mpr hj
  exact (Nat.mod_eq_of_lt (by have := j.val_lt; omega)).symm

private theorem shifted_val (j : Group v.d) (i : Fin v.k) :
    (j+v.shift i).val = (j.val+v.s i.val)%v.d := by
  rw [← ZMod.val_natCast, Nat.cast_add, ZMod.natCast_zmod_val, shift]

private theorem anchors (hd : 0 < v.D) (h : Bits.check v.d v.anchorTest) :
    Admissible v.a v.b := by
  have hh (j : Group v.d) := Bits.checked h j.val j.val_lt
  simp only [anchorTest, Bool.and_eq_true, beq_iff_eq, ← v.neg_val] at hh
  constructor
  · have h₀ := (hh 0).1.1
    simp at h₀
    simp [a,h₀]
  · intro j
    obtain ⟨hr,hi⟩ := (hh j).1.2
    simp [a,hr,hi]
  · intro j hj
    have h₁ := (hh j).1.1
    simp only [ZMod.val_eq_zero, hj, ite_false, beq_iff_eq] at h₁
    exact frac_norm hd h₁
  · intro j
    exact frac_norm hd (hh j).2

private theorem directions (he : 0 < v.E)
    (h : Bits.check v.d (fun j => Bits.check v.k (v.directionTest j))) :
    (∀ j l, v.AA (-j) l = - v.AA j l) ∧
    (∀ j l, |v.AA j l| ≤ 100) ∧ (∀ j l, |v.BB j l| ≤ 100) := by
  have hh (j : Group v.d) (l : Fin v.k) :=
    Bits.checked (Bits.checked h j.val j.val_lt) l.val l.isLt
  simp only [directionTest, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, ← v.neg_val] at hh
  refine ⟨?_,fun j l => dir_bound he (hh j l).1.2, fun j l => dir_bound he (hh j l).2⟩
  intro j l
  simp [AA,(hh j l).1.1,neg_div]

theorem residue_eq (i : Fin v.k) :
    part (v.imag i) (corr v.a v.b (v.shift i)) = (v.residue i.val : ℝ) / ↑(v.D*v.D) := by
  unfold residue corr
  apply sum_bridge
  intro j
  rw [part_add, Int.cast_add, add_div]
  simp only [a, b, imag, v.shifted_val]
  exact congrArg₂ (· + ·) (prod_scale ..) (prod_scale ..)

theorem jacNumer_eq (i l : Fin v.k) :
    part (v.imag i) (deriv v.a v.AA (v.shift i) l + deriv v.b v.BB (v.shift i) l) =
      (v.jacNumer i.val l.val : ℝ) / ↑(v.D*v.D*v.E) := by
  unfold jacNumer deriv
  rw [← Finset.sum_add_distrib]
  apply sum_bridge
  intro j
  rw [part_add, Int.cast_add, add_div]
  simp only [a, b, AA, BB, imag, v.shifted_val]
  exact congrArg₂ (· + ·) (jac_scale ..) (jac_scale ..)

theorem jacError_eq (hd : 0 < v.D) (he : 0 < v.E) (i l : Fin v.k) :
    part (v.imag i) (deriv v.a v.AA (v.shift i) l + deriv v.b v.BB (v.shift i) l) -
      (if i = l then 1 else 0) = (v.jacError i.val l.val : ℝ) / ↑(v.D*v.D*v.E) := by
  rw [v.jacNumer_eq, jacError, Int.cast_sub, sub_div]
  by_cases hil : i = l
  · subst l
    simp [show (v.D:ℝ) ≠ 0 by positivity, show (v.E:ℝ) ≠ 0 by positivity]
  · have hne : i.val ≠ l.val := mt Fin.ext hil
    simp [hil,hne]

theorem ready (h : v.readyOK) : Ready v.a v.b v.AA v.BB v.shift v.imag := by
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
end FR09.Orbit.Input
