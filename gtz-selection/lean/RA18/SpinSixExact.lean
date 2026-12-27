module
public import RA18.Spectral
@[expose] public section
/-! Weighted row selection in a neighborhood of the six icosahedral lines. -/
open Matrix Finset
noncomputable section
namespace RA18.Spin.Six.Exact
set_option maxHeartbeats 6000000

def s := Real.sqrt 5
def c := s/10
def d := 1/2-c
def L := 1/2+c
def ν := s-2
def b := d/2
def e := 3/10-c
def k := 1/2-2*c
def f := L/2
def g := 3*s/5-1
def τ := (13*s-5)/20
def h := 7/11-s/110-d

lemma sqs : s^2 = 5 := Real.sq_sqrt (by norm_num)
lemma cube : s^3 = 5*s := by rw [pow_succ,sqs]
lemma lo : 22360/10000 < s := by
  have hn : 0 ≤ s := Real.sqrt_nonneg _
  nlinarith only [sqs,hn]
lemma hi : s < 22361/10000 := by nlinarith only [sqs]

set_option linter.unusedSimpArgs false
local macro "gold" : tactic =>
  `(tactic|
    (simp only [h,τ,g,f,k,e,b,ν,d,L,c]
     linarith only [lo,hi,sqs,cube]))

def Allow (w x z : ℝ) : Prop := ∀ p q r : ℝ,
  w*p^2+x*q^2+z*r^2 ≤ (p^2+q^2+r^2)/2 + 2*c*(p*q+p*r+q*r)

def Delta (w x z σ : ℝ) :=
  (1/2-w)*(1/2-x)*(1/2-z)-c^2*((1/2-w)+(1/2-x)+(1/2-z))+2*σ*c^3

lemma schur (w x z : ℝ) (hx : 0 < 1/2-x) (hm : 0 < (1/2-x)*(1/2-z)-c^2)
    (hd : 0 ≤ Delta w x z 1) : Allow w x z := by
  intro p q r
  apply le_of_mul_le_mul_left _ (mul_pos hx hm)
  unfold Delta at hd
  linarith only [mul_nonneg hm.le (sq_nonneg ((1/2-x)*q+c*(p+r))),
    sq_nonneg (((1/2-x)*(1/2-z)-c^2)*r+((1/2-x)*c-c^2)*p),
    mul_nonneg hx.le (mul_nonneg hd (sq_nonneg p))]

lemma flat (w x z : ℝ) (hw : w ≤ d) (hx : x ≤ d) (hz : z ≤ d) : Allow w x z := by
  intro p q r
  have hc : 0 < c := by gold
  unfold d at hw hx hz
  linarith only [mul_le_mul_of_nonneg_right hw (sq_nonneg p),
    mul_le_mul_of_nonneg_right hx (sq_nonneg q),mul_le_mul_of_nonneg_right hz (sq_nonneg r),
    mul_nonneg hc.le (sq_nonneg (p+q+r))]

theorem large : τ-4*d < 1/10 ∧ τ < 2*h+2*d ∧ Allow h (1/10) (1/10) := by
  refine ⟨by gold,by gold,?_⟩
  apply schur
  · norm_num
  · gold
  unfold Delta; gold

def Capacity (x y z H K : ℝ) : Prop :=
  τ ≤ x+y+z+H+2*K ∧ Allow H x z ∧ Allow K y z

theorem vertices :
    Capacity b 0 0 g f ∧
    Capacity e e 0 (4/5-s/5) (4/5-s/5) ∧
    Capacity k k k (1/2-s/15) (1/2-s/15) ∧
    Capacity d 0 0 d f ∧ Capacity d d 0 d d ∧ Capacity d d d d d := by
  have hb : Allow g b 0 := by
    apply schur
    · gold
    · gold
    unfold Delta; gold
  have hf : Allow f 0 0 := by
    apply schur
    · norm_num
    · gold
    unfold Delta; gold
  have he : Allow (4/5-s/5) e 0 := by
    apply schur
    · gold
    · gold
    unfold Delta; gold
  have hk : Allow (1/2-s/15) k k := by
    apply schur
    · gold
    · gold
    unfold Delta; gold
  have hd : Allow d d 0 := flat _ _ _ le_rfl le_rfl (by gold)
  have hl : Allow d d d := flat _ _ _ le_rfl le_rfl le_rfl
  exact ⟨⟨by gold,hb,hf⟩,⟨by gold,he,he⟩,⟨by gold,hk,hk⟩,⟨by gold,hd,hf⟩,
    ⟨by gold,hd,hd⟩,⟨by gold,hl,hl⟩⟩

def W : Fin 6 → ℝ := ![g,0,f,0,f,b]
def S : Matrix (Fin 6) (Fin 6) ℝ :=
  !![ 1, 1, 1, 1, 1,-1;
      1, 1,-1,-1, 1,-1;
      1,-1, 1, 1, 1, 1;
      1,-1, 1, 1,-1,-1;
      1, 1, 1,-1, 1, 1;
     -1,-1, 1,-1, 1, 1]

theorem budget : (∀ i, 0 ≤ W i) ∧ ∑ i, W i = τ := by
  constructor
  · intro i
    fin_cases i <;> simp [W] <;> gold
  simp [W,Fin.sum_univ_succ]
  gold

theorem witness (i j k : Fin 6) (hij : i < j) (hjk : j < k) :
    Delta (W i) (W j) (W k) (S i j*S i k*S j k) ≤ 0 ∨
    (1/2-W i)*(1/2-W j) ≤ c^2 := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> try omega
  all_goals
    simp [Delta,W,S]
    first | left; gold | right; gold

#print axioms large
#print axioms vertices
#print axioms budget
#print axioms witness
end RA18.Spin.Six.Exact
