module
public import RA18.SphereCoords
@[expose] public section

/-! Homogeneous form constraints from one and two row exchanges. -/
open Matrix Finset RA18.NearTetra
noncomputable section
namespace RA18.Sphere
set_option maxHeartbeats 1500000
set_option linter.style.longLine false

abbrev distinct (i j k : Idx) := i ≠ j ∧ j ≠ k ∧ k ≠ i

def First (x y z : ℝ) (v : Vec) : Prop :=
  (∀ i, v i ^ 2 ≤ quad (G x y z) v) ∧
  ∀ i j k, distinct i j k → |G x y z j k| < 2/3 →
    D x y z * v i ^ 2 + G x y z j k * (G x y z *ᵥ v) j * (G x y z *ᵥ v) k ≤
      5/9 * quad (G x y z) v

def minor (v u : Vec) (j k : Idx) := (v j*u k-v k*u j)^2

def Further (x y z : ℝ) (v u : Vec) : Prop :=
  First x y z u ∧ score u ≤ score v * quad (G x y z) u ∧
  ∀ i j k, distinct i j k →
    minor v u j k ≤ quad (G x y z) u ∧
    ((G x y z *ᵥ v) i ^ 2 < 4/9 →
      D x y z * minor v u j k +
        (G x y z *ᵥ v) i * (G x y z *ᵥ u) i * form (G x y z) v u ≤
          5/9 * quad (G x y z) u)

variable {A : Rows} {w : Weights} {a b c v u t : Vec} {x y z : ℝ}
    {σ : Equiv.Perm Six} {p : Idx → Vec}

lemma exchange_one (i j k : Idx) (hd : distinct i j k) (v : Vec) :
    Vol (e j) (e k) v = v i ^ 2 := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> first
    | exact absurd hd (by decide)
    | norm_num [Vol,e,tri,Matrix.det_fin_three,Pi.single_apply]

lemma exchange_two (i j k : Idx) (hd : distinct i j k) (v u : Vec) :
    Vol (e i) v u = minor v u j k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> first
    | exact absurd hd (by decide)
    | norm_num [Vol,e,tri,Matrix.det_fin_three,Pi.single_apply,minor]
  all_goals ring

lemma realRow_e (B : Mat) (i : Idx) : realRow B (e i) = B i := by
  rw [realRow,e,mulVec_transpose,single_one_vecMul]; rfl

lemma vol_mul (B : Mat) (v u t : Vec) :
    Vol (realRow B v) (realRow B u) (realRow B t) = B.det^2 * Vol v u t := by
  have he : tri (realRow B v) (realRow B u) (realRow B t)=tri v u t * B := by
    simp only [realRow,mulVec_transpose]
    ext i j
    fin_cases i <;> rfl
  rw [Vol,he,det_mul,mul_pow,mul_comm,Vol]

lemma wall (hx : |a ⬝ᵥ b| < 2/3) (ha : Members A a) (hb : Members A b)
    (hc : Members A c) (h : Bad A w) :
    Vol a b c + (a ⬝ᵥ b)*(a ⬝ᵥ c)*(b ⬝ᵥ c) ≤ 5/9 := by
  have hf := h.miss a b c ha hb hc hx
  rw [vol_gram (ha.unit h.unit) (hb.unit h.unit) (hc.unit h.unit)]
  unfold F at hf
  linarith only [hf]

lemma Base.limit (h : Base A w a b c x y z)
    (hv : Members A (realRow (tri a b c) v))
    (hu : Members A (realRow (tri a b c) u))
    (ht : Members A (realRow (tri a b c) t)) :
    Vol v u t ≤ 1 := by
  have hb := members_max h.top hv hu ht
  rw [vol_mul,show (tri a b c).det^2=D x y z from h.vol,h.vol] at hb
  exact le_of_mul_le_mul_left (by rw [mul_one]; exact hb) h.dom.pos

lemma Base.wall (h : Base A w a b c x y z)
    (hv : Members A (realRow (tri a b c) v))
    (hu : Members A (realRow (tri a b c) u))
    (ht : Members A (realRow (tri a b c) t))
    (hx : |form (G x y z) v u| < 2/3) :
    D x y z * Vol v u t + form (G x y z) v u * form (G x y z) v t *
      form (G x y z) u t ≤ 5/9 := by
  rw [h.primal] at hx
  have he := Sphere.wall hx hv hu ht h.bad
  rwa [vol_mul,show (tri a b c).det^2=D x y z from h.vol,← h.primal,← h.primal,← h.primal] at he

lemma form_e (L : Mat) (i : Idx) (v : Vec) : form L (e i) v=(L *ᵥ v) i := by
  rw [form,e,single_one_dotProduct]

lemma form_e_e (L : Mat) (i j : Idx) : form L (e i) (e j)=L i j := by
  rw [form_e,e,mulVec_single_one]; rfl

lemma Coords.basis_e (h : Coords A w a b c x y z σ p) (i : Idx) :
    Members A (realRow (tri a b c) (e i)) := by
  rw [realRow_e]
  exact h.fixed i

theorem Coords.first (h : Coords A w a b c x y z σ p) (l : Idx) :
    First x y z (p l) := by
  refine ⟨fun i => ?_,fun i j k hd hx => ?_⟩
  · have aux (j k : Idx) (hd : distinct i j k) : p l i ^ 2 ≤ quad (G x y z) (p l) := by
      rw [h.normal,← exchange_one i j k hd]
      exact h.limit (h.basis_e j) (h.basis_e k) (h.residual l)
    fin_cases i
    · exact aux 1 2 (by decide)
    · exact aux 2 0 (by decide)
    · exact aux 0 1 (by decide)
  · have he := h.wall (h.basis_e j) (h.basis_e k) (h.residual l) (by
      rw [form_e_e]; exact hx)
    rw [exchange_one i j k hd,form_e_e,form_e,form_e] at he
    rw [h.normal,mul_one]
    exact he

theorem Coords.further (h : Coords A w a b c x y z σ p) (l m : Idx)
    (hf : score (p m) ≤ score (p l)) : Further x y z (p l) (p m) := by
  refine ⟨h.first m,by rw [h.normal,mul_one]; exact hf,fun i j k hd => ?_⟩
  constructor
  · rw [h.normal,← exchange_two i j k hd]
    exact h.limit (h.basis_e i) (h.residual l) (h.residual m)
  intro hs
  have hx : |(G x y z *ᵥ p l) i| < 2/3 := by
    by_contra! ht
    have hu := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2/3) ht 2
    rw [sq_abs] at hu
    linarith only [hs,hu]
  have he := h.wall (h.basis_e i) (h.residual l) (h.residual m) (by rw [form_e]; exact hx)
  rw [exchange_two i j k hd,form_e,form_e] at he
  rw [h.normal,mul_one]
  exact he

#print axioms Coords.first
#print axioms Coords.further
end RA18.Sphere
