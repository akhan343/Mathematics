module
public import RA18.SphereRegular
@[expose] public section

/-! Scalar rigidity for tetrahedral pair tests. -/
open Matrix Finset RA18.NearTetra
noncomputable section
namespace RA18.Sphere
set_option maxHeartbeats 1600000
set_option linter.style.longLine false

def PairIneq (x y z : ℝ) := y*z ≤ x^2 ∧ x*z ≤ y^2 ∧ x*y ≤ z^2
def Both (x y z : ℝ) := |y*z| ≤ x^2 ∧ |x*z| ≤ y^2 ∧ |x*y| ≤ z^2
def Flat (x y z : ℝ) := x^2=1/9 ∧ y^2=1/9 ∧ z^2=1/9

variable {ι : Type} {A : Frame ι 3} {a b c v : Vec} {x y z : ℝ}

lemma TriangleIn.pairs (h : TriangleIn A a b c) (hu : UnitFamily A)
    (hm : WeakMiss A) (hv : Members A v) :
    PairIneq (proj a b c v 0) (proj a b c v 1) (proj a b c v 2) := by
  have hp := h.sum (hv.unit hu)
  have h1 := hm _ _ _ h.mb h.mc hv (by rw [h.bc]; norm_num)
  have h2 := hm _ _ _ h.ma h.mc hv (by rw [h.ac]; norm_num)
  have h3 := hm _ _ _ h.ma h.mb hv (by rw [h.ab]; norm_num)
  obtain ⟨ha,hb,hc,_⟩ := formula a b c v
  rw [h.bc,hb,hc,F] at h1
  rw [h.ac,ha,hc,F] at h2
  rw [h.ab,ha,hb,F] at h3
  exact ⟨by linarith only [h1,hp],by linarith only [h2,hp],by linarith only [h3,hp]⟩

lemma TetraIn.both (h : TetraIn A a b c) (hu : UnitFamily A)
    (hm : WeakMiss A) (hv : Members A v) :
    Both (proj a b c v 0) (proj a b c v 1) (proj a b c v 2) := by
  have hp := h.sum (hv.unit hu)
  have h1 := hm _ _ _ h.ma h.md hv (by rw [h.d.2.1]; norm_num)
  have h2 := hm _ _ _ h.mb h.md hv (by rw [h.d.2.2.1]; norm_num)
  have h3 := hm _ _ _ h.mc h.md hv (by rw [h.d.2.2.2]; norm_num)
  obtain ⟨ha,hb,hc,hd⟩ := formula a b c v
  rw [h.d.2.1,ha,hd,F] at h1
  rw [h.d.2.2.1,hb,hd,F] at h2
  rw [h.d.2.2.2,hc,hd,F] at h3
  obtain ⟨p,q,r⟩ := h.pairs hu hm hv
  exact ⟨abs_le.mpr ⟨by linarith only [h1,hp],p⟩,abs_le.mpr ⟨by linarith only [h2,hp],q⟩,
    abs_le.mpr ⟨by linarith only [h3,hp],r⟩⟩

lemma tight_pair (hy : y ≠ 0) (hz : z ≠ 0)
    (h1 : |y*z| ≤ x^2) (h2 : |x*z| ≤ y^2) (h3 : |x*y| ≤ z^2) : x^2=|y*z| := by
  apply le_antisymm _ h1
  apply le_of_mul_le_mul_right _ (abs_pos.mpr (mul_ne_zero hy hz))
  have he := mul_le_mul h2 h3 (abs_nonneg _) (sq_nonneg _)
  rw [← abs_mul,show x*z*(x*y)=x^2*(y*z) by ring,abs_mul,abs_of_nonneg (sq_nonneg _)] at he
  rw [← pow_two,sq_abs,mul_pow]
  exact he

lemma cube_abs {a b : ℝ} (he : a^2*|a|=b^2*|b|) : a^2=b^2 := by
  have hh : |a|^3=|b|^3 := by rw [pow_succ _ 2,pow_succ _ 2,sq_abs,sq_abs]; exact he
  have hk := (pow_left_inj₀ (abs_nonneg a) (abs_nonneg b) (by decide : 3 ≠ 0)).mp hh
  rw [← sq_abs,hk,sq_abs]

theorem Both.flat (h : Both x y z) (hs : x^2+y^2+z^2=1/3)
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) : Flat x y z := by
  obtain ⟨h1,h2,h3⟩ := h
  have he := tight_pair hy hz h1 h2 h3
  have hf := tight_pair (x:=y) hx hz h2 h1 (by rw [mul_comm]; exact h3)
  have hg := tight_pair (x:=z) hx hy h3 (by rw [mul_comm]; exact h1) (by rw [mul_comm]; exact h2)
  have hab : x^2=y^2 := cube_abs (by rw [he,hf,abs_mul,abs_mul]; ring)
  have hac : x^2=z^2 := cube_abs (by rw [he,hg,abs_mul,abs_mul]; ring)
  exact ⟨by linarith only [hs,hab,hac],by linarith only [hs,hab,hac],by linarith only [hs,hab,hac]⟩

lemma PairIneq.rigid (h : PairIneq x y z) (hs : x^2+y^2+z^2=1/3)
    (hp : 0 < P x y z) : (x+y+z)^2=1 := by
  obtain ⟨h1,h2,h3⟩ := h
  unfold P at hp
  have hx : 0 < x*(x+y+z) := by linarith only [h1,hp]
  have hy : 0 < y*(x+y+z) := by linarith only [h2,hp]
  have hz : 0 < z*(x+y+z) := by linarith only [h3,hp]
  have aux {a b : ℝ} (ha : 0 < a*(x+y+z)) (hb : 0 < b*(x+y+z)) : 0 < a*b := by
    apply pos_of_mul_pos_left _ (sq_nonneg (x+y+z))
    rw [show a*b*(x+y+z)^2=a*(x+y+z)*(b*(x+y+z)) by ring]
    exact mul_pos ha hb
  have hxy := aux hx hy
  have hxz := aux hx hz
  have hyz := aux hy hz
  have hb : Both x y z :=
    ⟨by rwa [abs_of_pos hyz],by rwa [abs_of_pos hxz],by rwa [abs_of_pos hxy]⟩
  have nx := left_ne_zero_of_mul hx.ne'
  have ny := left_ne_zero_of_mul hy.ne'
  have nz := left_ne_zero_of_mul hz.ne'
  obtain ⟨ex,ey,ez⟩ := hb.flat hs nx ny nz
  have he : x=y := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (ex.trans ey.symm) with e|e
    · exact e
    rw [e] at hxy
    linarith only [hxy,sq_nonneg y]
  have hf : x=z := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (ex.trans ez.symm) with e|e
    · exact e
    rw [e] at hxz
    linarith only [hxz,sq_nonneg z]
  rw [← he,← hf]
  linarith only [ex]

#print axioms PairIneq.rigid
#print axioms TetraIn.both
end RA18.Sphere
