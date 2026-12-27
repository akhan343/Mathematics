module
public import RA18.Spectral
@[expose] public section
/-! An equal-norm tight frame for which *all* maximum-volume triples fail. -/
open Matrix
noncomputable section
namespace RA18.MaxVolume

abbrev I := Fin 6
abbrev J := Fin 3
def a : I → J → ℤ := ![![21,20,0],![21,-20,0],![0,21,20],![0,21,-20],
  ![20,0,21],![-20,0,21]]
def v : I → J → ℤ := ![![2,0,5],![2,0,-5],![5,2,0],![-5,2,0],![0,5,2],![0,-5,2]]

def vol (i j k : I) :=
  a i 0*a j 1*a k 2 - a i 0*a j 2*a k 1 -
  a i 1*a j 0*a k 2 + a i 1*a j 2*a k 0 +
  a i 2*a j 0*a k 1 - a i 2*a j 1*a k 0

def energy (i l : I) :=
  (a i 0*v l 0 + (a i 1*v l 1+a i 2*v l 2))^2

set_option maxHeartbeats 4000000 in
private lemma enumeration : ∀ i j k, |vol i j k| ≤ 17640 ∧
    (17640 ≤ |vol i j k| → ∃ l, energy i l+ (energy j l+energy k l) = 7753) := by
  decide +kernel

def A : Frame I 3 := Matrix.of fun i j => (a i j : ℝ)
def c := (Real.sqrt 1682)⁻¹
def U : Frame I 3 := c • A
def x (l : I) : J → ℝ := fun i => (v l i : ℝ)
def good : J ↪ I := ⟨![0,2,4], by intro i j; fin_cases i <;> fin_cases j <;> decide⟩
def bad : J ↪ I := ⟨![0,1,4], by intro i j; fin_cases i <;> fin_cases j <;> decide⟩

lemma positive : 0 < c := by unfold c; positivity
lemma square : c*c = 1/1682 := by
  unfold c
  rw [← mul_inv,← sq,Real.sq_sqrt (by norm_num)]
  ring

lemma isometry : ortho U := by
  unfold ortho U
  have h : Aᵀ * A = (1682:ℝ) • (1 : Matrix J J ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply,Function.swap,A,a,Fin.sum_univ_succ,one_apply]
  rw [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, h, smul_smul, square,smul_smul]
  norm_num

lemma lengths (i : I) : U i ⬝ᵥ U i = 1/2 := by
  have h : A i ⬝ᵥ A i = 841 := by
    fin_cases i <;> norm_num [dotProduct,A,a,Fin.sum_univ_succ]
  change (c • A i) ⬝ᵥ (c • A i) = _
  rw [smul_dotProduct,dotProduct_smul,h,smul_eq_mul,smul_eq_mul,← mul_assoc c c,square]
  norm_num

lemma volume (e : J ↪ I) : |(rows U e).det| = c^3 * |(vol (e 0) (e 1) (e 2) : ℝ)| := by
  change |(c • rows A e).det| = _
  rw [Matrix.det_smul,abs_mul,abs_pow,abs_of_pos positive]
  simp [J,vol,rows,Matrix.det_fin_three,A]

lemma succeeds : floorAt 6 (rows U good) := by
  intro y
  have h : (rows A good *ᵥ y) ⬝ᵥ (rows A good *ᵥ y) =
      421*(y ⬝ᵥ y) + 420*(y 0+y 1+y 2)^2 := by
    simp [A,a,rows,good,mulVec,dotProduct,Fin.sum_univ_succ]
    ring
  change _ ≤ (6:ℕ) * (((c • rows A good) *ᵥ y) ⬝ᵥ ((c • rows A good) *ᵥ y))
  rw [smul_mulVec,smul_dotProduct,dotProduct_smul,h,smul_eq_mul,smul_eq_mul,← mul_assoc c c,square]
  push_cast
  linarith [self_nn y,sq_nonneg (y 0+y 1+y 2)]

lemma fails (e : J ↪ I) (h : 17640 ≤ |vol (e 0) (e 1) (e 2)|) : ¬floorAt 6 (rows U e) := by
  obtain ⟨l,hl⟩ := (enumeration (e 0) (e 1) (e 2)).2 h
  have hy : x l ⬝ᵥ x l = 29 := by
    fin_cases l <;> norm_num [dotProduct,x,v,Fin.sum_univ_succ]
  have hz : (rows A e *ᵥ x l) ⬝ᵥ (rows A e *ᵥ x l) = 7753 := by
    simp [rows,A,mulVec,x,dotProduct,Fin.sum_univ_succ,←sq]
    unfold energy at hl
    exact_mod_cast hl
  intro hf
  specialize hf (x l)
  change _ ≤ _ * (((c • rows A e) *ᵥ x l) ⬝ᵥ ((c • rows A e) *ᵥ x l)) at hf
  rw [hy,smul_mulVec,smul_dotProduct,dotProduct_smul,hz,smul_eq_mul,smul_eq_mul,
    ← mul_assoc c c,square] at hf
  norm_num at hf

theorem obstruction : ortho U ∧ (∀ i, U i ⬝ᵥ U i = 1/2) ∧ inverseBound 6 (rows U good) ∧
    ∀ e : J ↪ I, (∀ f : J ↪ I, |(rows U f).det| ≤ |(rows U e).det|) →
      ¬inverseBound 6 (rows U e) := by
  refine ⟨isometry,lengths,floor_iff_inverse.mp succeeds,fun e he => ?_⟩
  specialize he bad
  rw [volume,volume] at he
  have hb : vol (bad 0) (bad 1) (bad 2) = -17640 := by decide
  rw [hb] at he
  have h := le_of_mul_le_mul_left he (pow_pos positive 3)
  norm_num at h
  apply mt floor_iff_inverse.mpr
  exact fails e (by exact_mod_cast h)

#print axioms obstruction
end RA18.MaxVolume
