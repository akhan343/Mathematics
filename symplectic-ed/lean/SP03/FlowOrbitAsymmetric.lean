module
public import SP03.FlowOrbitMatrix

/-! A degree-28 variant of the packed certificate. Two extra units ensure
that no paired sign can take the transpose of a point to itself. -/
@[expose] public section
noncomputable section
namespace SP03.Triple.FourSplit.FlowOrbit.Asymmetric
open Matrix PrimeLift
variable {K : Type} [Field K] {t : K} {A : CMat} {Y : Mat 4 K}
variable [CharP K 1009]
def zeroTest (g : Code) (q : ℕ) (a : Code) : Bool :=
  let u := a + g * read 28 q
  decide (u.mass < radix) && test 56 u.value

theorem zeroTest_ok {g a : Code} {u : K} (hg : Valid t g 0) (ha : Valid t a u) {q : ℕ}
    (h : zeroTest g q a = true) : u = 0 := by
  obtain ⟨f,r,s,e⟩ := ha.add (hg.mul (read_ok t 28 q))
  change (decide ((a + g * read 28 q).mass < radix) && test 56 (a + g * read 28 q).value) = true at h
  rw [Bool.and_eq_true,decide_eq_true_iff,←r,←s] at h
  rw [zero_mul,add_zero] at e
  exact e.symm.trans (test_ok t 56 f h.1 h.2)

def part (a : ℕ) (i j : Ix) : ℕ :=
  (a >>> (280 * (8 * idx i + idx j))) % (2 ^ 280)
def tableC (a : ℕ) : CMat := of (fun i j => read 28 (part a i j))
def tableK (t : K) (a : ℕ) : Mat 4 K := of (fun i j => val t 28 (part a i j))
omit [CharP K 1009] in
theorem table_ok (t : K) (a : ℕ) : MValid t (tableC a) (tableK t a) :=
  fun i j => read_ok t 28 (part a i j)
def checkMat (g : Code) (q : ℕ) (X : CMat) : Bool :=
  all fun i => all fun j => zeroTest g (part q i j) (X i j)

variable {g : Code} {q : ℕ}
theorem checkMat_ok (hg : Valid t g 0) (a : MValid t A Y)
    (h : checkMat g q A = true) : Y=0 :=
  Matrix.ext fun i j => zeroTest_ok hg (a i j) (each (each h i) j)

def colTest (g : Code) (x : ℕ) (i j : Ix) (B q : ℕ) : Bool :=
  checkMat g q (cSlope dataC (tableC x) (tableC B) - single i j 1)
def invTest (g : Code) (x : ℕ) (b r : Array ℕ) : Bool :=
  all fun i => all fun j => colTest g x i j (b[8*idx i + idx j]?.getD 0) (r[8*idx i+idx j]?.getD 0)
theorem invertible (hg : Valid t g 0) {x : ℕ} {b r : Array ℕ}
    (h : invTest g x b r = true) : (jac (diagonal (dataK K)) (tableK t x)).det ≠ 0 := by
  rw [jac_det,← isUnit_iff_ne_zero,← LinearMap.isUnit_iff_isUnit_det,
    LinearMap.isUnit_iff_ker_eq_bot,LinearMap.ker_eq_bot]
  apply LinearMap.injective_iff_surjective.mpr
  intro W
  let v := Matrix.stdBasis K Ix Ix
  let H := fun i j => tableK t (b[8*idx i + idx j]?.getD 0)
  have u (a : Ix × Ix) : op (diagonal (dataK K)) (tableK t x) (H a.1 a.2)=v a := by
    rw [Matrix.stdBasis_eq_single]
    exact sub_eq_zero.mp (checkMat_ok hg
      ((slope_ok (data_ok t) (table_ok t x) (table_ok t _)).sub (unit_ok t a.1 a.2))
      (each (each h a.1) a.2))
  exact ⟨∑ a, (v.repr W a) • H a.1 a.2,by
    rw [map_sum]; simp only [map_smul,u]; exact v.sum_repr W⟩



def shapeTest (x : ℕ) : Bool :=
  all fun i => all fun j => idx i / 4 == idx j / 4 || part x i j == 0
def supportTest (g : Code) (x b r : ℕ) : Bool :=
  let atJ := fun j : Fin 4 =>
    zeroTest g (part r left (.inl j)) (tableC x left (.inl j)*read 28 (part b left (.inl j))-1)
  atJ 1 && atJ 2 && atJ 3

abbrev nextIx : Ix := .inl 1
def seedTest (g : Code) (x q b r w : ℕ) : Bool :=
  checkMat g q (cEq dataC (tableC x)) && shapeTest x && supportTest g x b r &&
    zeroTest g w (tableC x left left + num 2 - letter * letter) &&
    zeroTest g (part r left left) ((tableC x left nextIx - tableC x nextIx left) *
      read 28 (part b left left)-1) &&
    zeroTest g (part r nextIx left) ((tableC x left nextIx + tableC x nextIx left) *
      read 28 (part b nextIx left)-1)
def Seed (X : Mat 4 K) (u : K) : Prop :=
  Simple (diagonal (dataK K)) X ∧ mirror X = X ∧
    (∀ j : Fin 3, X left (.inl j.succ) ≠ 0) ∧ X left nextIx ≠ X nextIx left ∧
    X left nextIx ≠ -X nextIx left ∧ X left left + 2 = u

omit [CharP K 1009] in
theorem shape_ok (t : K) {x : ℕ} (h : shapeTest x = true) :
    mirror (tableK t x) = tableK t x := by
  ext i j
  have r := each (each h i) j
  rw [mirror,mul_diagonal,diagonal_mul]
  have e : val t 28 0 = 0 := by
    suffices a : ∀ n, val t n 0 = 0 from a 28
    intro n
    induction n with
    | zero => rfl
    | succ n ih => simp [val,ih]
  cases i with
  | inl i =>
    cases j with
    | inl j => simp [parity]
    | inr j =>
      have a : part x (.inl i) (.inr j) = 0 := by
        simp only [Bool.or_eq_true,beq_iff_eq,idx,Sum.elim_inl,Sum.elim_inr] at r
        omega
      simp [tableK,a,e]
  | inr i =>
    cases j with
    | inr j => simp [parity]
    | inl j =>
      have a : part x (.inr i) (.inl j) = 0 := by
        simp only [Bool.or_eq_true,beq_iff_eq,idx,Sum.elim_inl,Sum.elim_inr] at r
        omega
      simp [tableK,a,e]

theorem support_ok (hg : Valid t g 0) {x b r : ℕ} (h : supportTest g x b r = true)
    (j : Fin 3) : tableK t x left (.inl j.succ) ≠ 0 := by
  have u : zeroTest g (part r left (.inl j.succ))
      (tableC x left (.inl j.succ)*read 28 (part b left (.inl j.succ))-1) = true := by
    simp only [supportTest,Bool.and_eq_true] at h
    fin_cases j
    · exact h.1.1
    · exact h.1.2
    · exact h.2
  have z := zeroTest_ok hg (((table_ok t x left (.inl j.succ)).mul (read_ok t _ _)).sub (one_ok t)) u
  intro e
  simp [e] at z


theorem seed_ok (hg : Valid t g 0) {x b r w : ℕ} {B R : Array ℕ}
    (s : seedTest g x q b r w = true) (i : invTest g x B R = true) : Seed (tableK t x) (t^2) := by
  simp only [seedTest,Bool.and_eq_true] at s
  obtain ⟨⟨⟨⟨⟨eq,sh⟩,su⟩,co⟩,a⟩,b⟩ := s
  refine ⟨⟨checkMat_ok hg (eq_ok (data_ok t) (table_ok t x)) eq,invertible hg i⟩,
    shape_ok _ sh,support_ok hg su,?_,?_,?_⟩
  · have z := zeroTest_ok hg ((((table_ok t x left nextIx).sub (table_ok t x nextIx left)).mul
      (read_ok t _ _)).sub (one_ok t)) a
    intro e
    simp [e] at z
  · have z := zeroTest_ok hg ((((table_ok t x left nextIx).add (table_ok t x nextIx left)).mul
      (read_ok t _ _)).sub (one_ok t)) b
    intro e
    simp [e] at z
  have z := zeroTest_ok hg (((table_ok t x left left).add (num_ok t 2)).sub
    ((letter_ok t).mul (letter_ok t))) co
  simpa only [Nat.cast_ofNat,pow_two] using sub_eq_zero.mp z
end SP03.Triple.FourSplit.FlowOrbit.Asymmetric

