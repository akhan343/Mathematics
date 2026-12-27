module
public import RA18.SpherePatch
@[expose] public section

/-! Validity of the concrete separating wall families. -/
open Matrix Finset RA18.NearTetra
noncomputable section
namespace RA18.Sphere
set_option maxHeartbeats 1600000
set_option linter.style.longLine false

def Wall (P : Vec → Prop) (M : Mat) := ∀ u : Vec, P u → 0 ≤ quad M u

/-- All appearances of the fourth direction are through its outer product. -/
def Cmat (A : Mat) (j k : Idx) :=
  A j j • (outer (e k) (e k)) + A k k • (outer (e j) (e j)) -
    (2*A j k) • outer (e j) (e k)

def singleM (x y z : ℝ) (i : Idx) := G x y z - outer (e i) (e i)
def tripleM (x y z : ℝ) (i j k : Idx) :=
   ((5:ℝ)/9) • G x y z - D x y z • outer (e i) (e i) -
    (G x y z j k) • outer (G x y z j) (G x y z k)
def scoreM (x y z t : ℝ) := t • G x y z - outer 1 1
def doubleM (x y z : ℝ) (A : Mat) (j k : Idx) := G x y z - Cmat A j k
def atripleM (x y z : ℝ) (A : Mat) (i j k : Idx) :=
  ((5:ℝ)/9) • G x y z - D x y z • Cmat A j k -
    outer (G x y z i) (G x y z *ᵥ (A *ᵥ G x y z i))
def sideM (x y z : ℝ) (l : Vec) (s : ℝ) := s^2 • G x y z - outer l l

def Superlevel (x y z : ℝ) (P : Vec → Prop) (L : Mat) (τ : ℝ) (u : Vec) :=
  P u ∧ τ*quad (G x y z) u ≤ quad L u

variable {P Q : Vec → Prop} {x y z τ s : ℝ} {i j k : Idx} {v l : Vec} {L : Mat}

lemma quad_sub (L M : Mat) (v : Vec) : quad (L-M) v = quad L v - quad M v :=
  form_sub _ _ _ _

lemma quad_smul (a : ℝ) (L : Mat) (v : Vec) : quad (a • L) v = a * quad L v :=
  form_smul _ _ _ _

lemma quad_C (v u : Vec) (j k : Idx) :
    quad (Cmat (outer v v) j k) u = minor v u j k := by
  rw [Cmat,quad_sub,quad,form_add]
  simp only [← show ∀ (L : Mat) (v : Vec), quad L v=form L v v from fun _ _ => rfl,
    quad_smul,quad_outer,e,single_one_dotProduct]
  simp [outer,minor,vecMulVec]
  ring

lemma G_symm (x y z : ℝ) : (G x y z)ᵀ=G x y z := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

lemma G_pull (x y z : ℝ) (u v : Vec) :
    (G x y z *ᵥ v) ⬝ᵥ u = form (G x y z) v u := by
  rw [form,dotProduct_mulVec,← mulVec_transpose,G_symm]

lemma outer_eval (v u : Vec) : outer v v *ᵥ u = (v ⬝ᵥ u) • v := by
  have he : outer v v=vecMulVec v v := by
    ext i j
    simp [outer]
    ring
  rw [he,vecMulVec_mulVec]
  ext i
  change v i*(v ⬝ᵥ u) = (v ⬝ᵥ u)*v i
  ring

lemma outer_image (x y z : ℝ) (v : Vec) (i : Idx) :
    G x y z *ᵥ (outer v v *ᵥ G x y z i) = (G x y z *ᵥ v) i • (G x y z *ᵥ v) := by
  rw [outer_eval,dotProduct_comm,mulVec_smul]
  rfl

lemma outer_test (x y z : ℝ) (v : Vec) (i : Idx) :
    (G x y z *ᵥ (outer v v *ᵥ G x y z i)) i = (G x y z *ᵥ v) i ^ 2 := by
  rw [outer_image,Pi.smul_apply,smul_eq_mul,pow_two]

lemma Wall.weaken (h : Wall P L) (hp : ∀ u, Q u → P u) : Wall Q L :=
  fun u hu => h u (hp u hu)

lemma Wall.single (x y z : ℝ) (i : Idx) : Wall (First x y z) (singleM x y z i) := by
  intro u hu
  rw [singleM,quad_sub,quad_coord]
  exact sub_nonneg.mpr (hu.1 i)

lemma Wall.triple (hd : distinct i j k) (hh : |G x y z j k| < 2/3) :
    Wall (First x y z) (tripleM x y z i j k) := by
  intro u hu
  rw [tripleM,quad_sub,quad_sub,quad_smul,quad_smul,quad_smul,quad_coord,quad_outer]
  have ht := hu.2 i j k hd hh
  rw [← mul_assoc (G x y z j k)]
  exact sub_nonneg.mpr (le_sub_iff_add_le'.mpr ht)

lemma Wall.score (ht : score v ≤ τ) : Wall (Further x y z v) (scoreM x y z τ) := by
  intro u hu
  rw [scoreM,quad_sub,quad_smul,quad_score]
  exact sub_nonneg.mpr (hu.2.1.trans (mul_le_mul_of_nonneg_right ht
    ((sq_nonneg _).trans (hu.1.1 0))))

lemma Wall.double (x y z : ℝ) (v : Vec) (hd : distinct i j k) :
    Wall (Further x y z v) (doubleM x y z (outer v v) j k) := by
  intro u hu
  rw [doubleM,quad_sub,quad_C]
  exact sub_nonneg.mpr (hu.2.2 i j k hd).1

lemma Wall.atriple (hd : distinct i j k)
    (hh : (G x y z *ᵥ (outer v v *ᵥ G x y z i)) i < 4/9) :
    Wall (Further x y z v) (atripleM x y z (outer v v) i j k) := by
  intro u hu
  rw [outer_test] at hh
  rw [atripleM,quad_sub,quad_sub,quad_smul,quad_smul,quad_C,quad_outer,
    outer_image,smul_dotProduct,smul_eq_mul,G_pull]
  have ht := (hu.2.2 i j k hd).2 hh
  rw [mul_left_comm _ ((G x y z *ᵥ v) i),← mul_assoc ((G x y z *ᵥ v) i)]
  exact sub_nonneg.mpr (le_sub_iff_add_le'.mpr ht)

lemma Wall.side (x y z : ℝ) (v l : Vec) (s : ℝ) :
    Wall (Side x y z v l s) (sideM x y z l s) := by
  intro u hu
  rw [sideM,quad_sub,quad_smul,quad_outer,← pow_two]
  exact sub_nonneg.mpr hu.2

lemma Wall.dual (x y z : ℝ) (P : Vec → Prop) (L : Mat) (τ : ℝ) :
    Wall (Superlevel x y z P L τ) (L-τ • G x y z) := by
  intro u hu
  rw [quad_sub,quad_smul]
  exact sub_nonneg.mpr hu.2

#print axioms Wall.triple
#print axioms Wall.atriple
end RA18.Sphere
