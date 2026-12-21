module
public import SP03.FlowOrbitMatrix

/-! A variable-width certificate for a symmetric point with trivial sign stabilizer. -/
@[expose] public section
noncomputable section
namespace SP03.Triple.FourSplit.FlowOrbit.Symmetric
open Matrix PrimeLift
variable {K : Type} [Field K] {t : K} {A : CMat} {Y : Mat 4 K}
variable [CharP K 1009] (n : ℕ)
def zeroTest (g : Code) (q : ℕ) (a : Code) : Bool :=
  let u := a + g * read n q
  decide (u.mass < radix) && test (2*n) u.value

theorem zeroTest_ok {g a : Code} {u : K} (hg : Valid t g 0) (ha : Valid t a u) {q : ℕ}
    (h : zeroTest n g q a = true) : u = 0 := by
  obtain ⟨f,r,s,e⟩ := ha.add (hg.mul (read_ok t n q))
  change (decide ((a + g * read n q).mass < radix) && test (2*n) (a + g * read n q).value) = true at h
  rw [Bool.and_eq_true,decide_eq_true_iff,←r,←s] at h
  rw [zero_mul,add_zero] at e
  exact e.symm.trans (test_ok t (2*n) f h.1 h.2)

def part (a : ℕ) (i j : Ix) : ℕ :=
  (a >>> ((10*n) * (8 * idx i + idx j))) % (2 ^ (10*n))
def tableC (a : ℕ) : CMat := of (fun i j => read n (part n a i j))
def tableK (t : K) (a : ℕ) : Mat 4 K := of (fun i j => val t n (part n a i j))
omit [CharP K 1009] in
theorem table_ok (t : K) (a : ℕ) : MValid t (tableC n a) (tableK n t a) :=
  fun i j => read_ok t n (part n a i j)
def checkMat (g : Code) (q : ℕ) (X : CMat) : Bool :=
  all fun i => all fun j => zeroTest n g (part n q i j) (X i j)

variable {g : Code} {q : ℕ}
theorem checkMat_ok (hg : Valid t g 0) (a : MValid t A Y)
    (h : checkMat n g q A = true) : Y=0 :=
  Matrix.ext fun i j => zeroTest_ok n hg (a i j) (each (each h i) j)

def colTest (g : Code) (x : ℕ) (i j : Ix) (B q : ℕ) : Bool :=
  checkMat n g q (cSlope dataC (tableC n x) (tableC n B) - single i j 1)
def invTest (g : Code) (x : ℕ) (b r : Array ℕ) : Bool :=
  all fun i => all fun j => colTest n g x i j (b[8*idx i + idx j]?.getD 0) (r[8*idx i+idx j]?.getD 0)
theorem invertible (hg : Valid t g 0) {x : ℕ} {b r : Array ℕ}
    (h : invTest n g x b r = true) : (jac (diagonal (dataK K)) (tableK n t x)).det ≠ 0 := by
  rw [jac_det,← isUnit_iff_ne_zero,← LinearMap.isUnit_iff_isUnit_det,
    LinearMap.isUnit_iff_ker_eq_bot,LinearMap.ker_eq_bot]
  apply LinearMap.injective_iff_surjective.mpr
  intro W
  let v := Matrix.stdBasis K Ix Ix
  let H := fun i j => tableK n t (b[8*idx i + idx j]?.getD 0)
  have u (a : Ix × Ix) : op (diagonal (dataK K)) (tableK n t x) (H a.1 a.2)=v a := by
    rw [Matrix.stdBasis_eq_single]
    exact sub_eq_zero.mp (checkMat_ok n hg
      ((slope_ok (data_ok t) (table_ok n t x) (table_ok n t _)).sub (unit_ok t a.1 a.2))
      (each (each h a.1) a.2))
  exact ⟨∑ a, (v.repr W a) • H a.1 a.2,by
    rw [map_sum]; simp only [map_smul,u]; exact v.sum_repr W⟩




def shapeTest (x : ℕ) : Bool :=
  all fun i => all fun j => part n x i j == part n x j i
def supportTest (g : Code) (x b r : ℕ) : Bool :=
  let atJ := fun j : Fin 4 =>
    zeroTest n g (part n r left (.inl j)) (tableC n x left (.inl j)*read n (part n b left (.inl j))-1)
  atJ 1 && atJ 2 && atJ 3


abbrev nextIx : Ix := .inr 1
def seedTest (g : Code) (x q b r w : ℕ) : Bool :=
  checkMat n g q (cEq dataC (tableC n x)) && shapeTest n x && supportTest n g x b r &&
    zeroTest n g w (tableC n x left left + num 8 - letter * letter) &&
    zeroTest n g (part n r left nextIx) (tableC n x left nextIx * read n (part n b left nextIx)-1)
def Seed (X : Mat 4 K) (u : K) : Prop :=
  Simple (diagonal (dataK K)) X ∧ Xᵀ = X ∧
    (∀ j : Fin 3, X left (.inl j.succ) ≠ 0) ∧ X left nextIx ≠ 0 ∧ X left left + 8 = u

omit [CharP K 1009] in
theorem shape_ok (t : K) {x : ℕ} (h : shapeTest n x = true) :
    (tableK n t x)ᵀ = tableK n t x :=
  Matrix.ext fun i j => congrArg (val t n) (beq_iff_eq.mp (each (each h j) i))

theorem support_ok (hg : Valid t g 0) {x b r : ℕ} (h : supportTest n g x b r = true)
    (j : Fin 3) : tableK n t x left (.inl j.succ) ≠ 0 := by
  have u : zeroTest n g (part n r left (.inl j.succ))
      (tableC n x left (.inl j.succ)*read n (part n b left (.inl j.succ))-1) = true := by
    simp only [supportTest,Bool.and_eq_true] at h
    fin_cases j
    · exact h.1.1
    · exact h.1.2
    · exact h.2
  have z := zeroTest_ok n hg (((table_ok n t x left (.inl j.succ)).mul (read_ok t _ _)).sub (one_ok t)) u
  intro e
  simp [e] at z



theorem seed_ok (hg : Valid t g 0) {x b r w : ℕ} {B R : Array ℕ}
    (s : seedTest n g x q b r w = true) (i : invTest n g x B R = true) : Seed (tableK n t x) (t^2) := by
  simp only [seedTest,Bool.and_eq_true] at s
  obtain ⟨⟨⟨⟨eq,sh⟩,su⟩,co⟩,a⟩ := s
  refine ⟨⟨checkMat_ok n hg (eq_ok (data_ok t) (table_ok n t x)) eq,invertible n hg i⟩,
    shape_ok n _ sh,support_ok n hg su,?_,?_⟩
  · have z := zeroTest_ok n hg (((table_ok n t x left nextIx).mul (read_ok t _ _)).sub (one_ok t)) a
    intro e
    simp [e] at z
  have z := zeroTest_ok n hg (((table_ok n t x left left).add (num_ok t 8)).sub
    ((letter_ok t).mul (letter_ok t))) co
  simpa only [Nat.cast_ofNat,pow_two] using sub_eq_zero.mp z
end SP03.Triple.FourSplit.FlowOrbit.Symmetric

