module
public import SP03.FlowOrbitPack

/-! Full-rank residue certificates for the original square 64-variable equations.
All entries are polynomials of degree at most five in one residue parameter. -/
@[expose] public section
noncomputable section
namespace SP03.Triple.FourSplit.FlowOrbit
open Matrix PrimeLift
abbrev Ix := Idx 4
abbrev CMat := Mat 4 Code
def idx (i : Ix) := Sum.elim (fun a : Fin 4 => a.val) (fun a : Fin 4 => 4+a.val) i
def all (p : Ix → Bool) :=
  p (.inl 0) && p (.inl 1) && p (.inl 2) && p (.inl 3) &&
  p (.inr 0) && p (.inr 1) && p (.inr 2) && p (.inr 3)
theorem each {p : Ix → Bool} (u : all p=true) (i : Ix) : p i=true := by
  simp only [all,Bool.and_eq_true] at u
  rcases i with i|i <;> fin_cases i <;> tauto

def dot (A B : CMat) : CMat := of fun i j =>
  A i (.inl 0)*B (.inl 0) j + A i (.inl 1)*B (.inl 1) j +
  A i (.inl 2)*B (.inl 2) j + A i (.inl 3)*B (.inl 3) j +
  (A i (.inr 0)*B (.inr 0) j + A i (.inr 1)*B (.inr 1) j +
  A i (.inr 2)*B (.inr 2) j + A i (.inr 3)*B (.inr 3) j)
def rightJ (A : CMat) : CMat := of fun i => Sum.elim (fun j => - A i (.inr j)) (fun j => A i (.inl j))
def JC : CMat := rightJ (diagonal fun _ => 1)
def cEq (U X : CMat) : CMat :=
  let B := rightJ (dot (U-X)ᵀ X)
  dot (rightJ Xᵀ) X - JC + (B+Bᵀ)
def cSlope (U X H : CMat) : CMat :=
  let B := rightJ (dot (U-X)ᵀ H) - rightJ (dot Hᵀ X)
  dot (rightJ Hᵀ) X + dot (rightJ Xᵀ) H + (B+Bᵀ)

variable {K : Type} [Field K] {t : K} {A B : CMat} {Y Z : Mat 4 K}
def MValid (t : K) (A : CMat) (Y : Mat 4 K) : Prop := ∀ i j, Valid t (A i j) (Y i j)
theorem MValid.add (a : MValid t A Y) (b : MValid t B Z) : MValid t (A+B) (Y+Z) :=
  fun i j => (a i j).add (b i j)
theorem MValid.tr (a : MValid t A Y) : MValid t Aᵀ Yᵀ := fun i j => a j i
theorem MValid.mul (a : MValid t A Y) (b : MValid t B Z) : MValid t (dot A B) (Y*Z) := by
  intro i j
  rw [Matrix.mul_apply,Fintype.sum_sum_type,Fin.sum_univ_four,Fin.sum_univ_four]
  have v (k : Ix) := (a i k).mul (b k j)
  exact ((((v _).add (v _)).add (v _)).add (v _)).add ((((v _).add (v _)).add (v _)).add (v _))
theorem diag_ok {f : Ix → Code} {y : Ix → K} (h : ∀ i, Valid t (f i) (y i)) :
    MValid t (diagonal f) (diagonal y) := by
  intro i j
  by_cases e : i=j
  · subst j; simpa only [diagonal_apply_eq] using h i
  · rw [diagonal_apply_ne _ e,diagonal_apply_ne _ e]
    exact zero_ok t
theorem unit_ok (t : K) (i j : Ix) : MValid t (single i j 1) (single i j 1) := by
  intro k l
  rw [single_apply,single_apply]
  split
  · exact one_ok t
  · exact zero_ok t

variable [CharP K 1009]
theorem MValid.sub (a : MValid t A Y) (b : MValid t B Z) : MValid t (A-B) (Y-Z) :=
  fun i j => (a i j).sub (b i j)
theorem MValid.right (a : MValid t A Y) :
    MValid t (rightJ A) (Y * (- Matrix.J (Fin 4) K)) := by
  intro i j
  cases j with
  | inl j =>
    have e : (Y * (- Matrix.J (Fin 4) K)) i (.inl j) = -Y i (.inr j) := by
      simp [Matrix.mul_apply,Matrix.J,Matrix.one_apply]
    rw [e]; exact (a i _).neg
  | inr j =>
    have e : (Y * (- Matrix.J (Fin 4) K)) i (.inr j) = Y i (.inl j) := by
      simp [Matrix.mul_apply,Matrix.J,Matrix.one_apply]
    rw [e]; exact a i _
theorem jc_ok (t : K) : MValid t JC (- Matrix.J (Fin 4) K) := by
  have h := (diag_ok (fun _ : Ix => one_ok t)).right
  rw [diagonal_one,diagonal_one,Matrix.one_mul] at h
  exact h
theorem eq_ok (a : MValid t A Y) (b : MValid t B Z) :
    MValid t (cEq A B) (eqs Y Z) := by
  have p := ((a.sub b).tr.mul b).right
  exact ((b.tr.right.mul b).sub (jc_ok _)).add (p.add p.tr)
theorem slope_ok {H : CMat} {W : Mat 4 K} (a : MValid t A Y) (b : MValid t B Z)
    (c : MValid t H W) : MValid t (cSlope A B H) (slope Y Z W) := by
  have p := ((a.sub b).tr.mul c).right.sub (c.tr.mul b).right
  exact ((c.tr.right.mul b).add (b.tr.right.mul c)).add (p.add p.tr)


def input : Ix → ℕ := Sum.elim ![1,5,12,70] ![23,68,83,37]
def dataK (K : Type) [Field K] (i : Ix) : K := input i
def dataC : CMat := diagonal (fun i => num (input i))
omit [CharP K 1009] in
theorem data_ok (t : K) : MValid t dataC (diagonal (dataK K)) := diag_ok (fun i => num_ok t (input i))

def part (a : ℕ) (i j : Ix) : ℕ :=
  (a >>> (60 * (8 * idx i + idx j))) % (2 ^ 60)
def tableC (a : ℕ) : CMat := of (fun i j => read 6 (part a i j))
def tableK (t : K) (a : ℕ) : Mat 4 K := of (fun i j => val t 6 (part a i j))
omit [CharP K 1009] in
theorem table_ok (t : K) (a : ℕ) : MValid t (tableC a) (tableK t a) :=
  fun i j => read_ok t 6 (part a i j)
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


abbrev left : Ix := .inl 0
def shapeTest (x : ℕ) : Bool :=
  all fun i => all fun j => (part x i j == part x j i) &&
    (idx i / 4 == idx j / 4 || part x i j == 0)
def supportTest (g : Code) (x b r : ℕ) : Bool :=
  let atJ := fun j : Fin 4 =>
    zeroTest g (part r left (.inl j)) (tableC x left (.inl j)*read 6 (part b left (.inl j))-1)
  atJ 1 && atJ 2 && atJ 3
def seedTest (g : Code) (x q b r w : ℕ) : Bool :=
  checkMat g q (cEq dataC (tableC x)) && shapeTest x && supportTest g x b r &&
    zeroTest g w (tableC x left left + num 20 - letter * letter)
def Seed (X : Mat 4 K) (u : K) : Prop :=
  Simple (diagonal (dataK K)) X ∧ Xᵀ = X ∧ mirror X = X ∧
    (∀ j : Fin 3, X left (.inl j.succ) ≠ 0) ∧ X left left + 20 = u

omit [CharP K 1009] in
theorem shape_ok (t : K) {x : ℕ} (h : shapeTest x = true) :
    (tableK t x)ᵀ = tableK t x ∧ mirror (tableK t x) = tableK t x := by
  constructor
  · ext i j
    have z := each (each h j) i
    simp only [Bool.and_eq_true,beq_iff_eq] at z
    exact congrArg (val t 6) z.1
  ext i j
  have z := each (each h i) j
  simp only [Bool.and_eq_true] at z
  have r := z.2
  rw [mirror,mul_diagonal,diagonal_mul]
  have e : val t 6 0 = 0 := by simp [val]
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
      (tableC x left (.inl j.succ)*read 6 (part b left (.inl j.succ))-1) = true := by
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
  obtain ⟨a,m⟩ := shape_ok t s.1.1.2
  refine ⟨⟨checkMat_ok hg (eq_ok (data_ok t) (table_ok t x)) s.1.1.1,invertible hg i⟩,
    a,m,support_ok hg s.1.2,?_⟩
  have z := zeroTest_ok hg (((table_ok t x left left).add (num_ok t 20)).sub
    ((letter_ok t).mul (letter_ok t))) s.2
  simpa only [Nat.cast_ofNat,pow_two] using sub_eq_zero.mp z
end SP03.Triple.FourSplit.FlowOrbit

