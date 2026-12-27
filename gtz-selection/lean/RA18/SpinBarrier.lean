module
public import RA18.MomentSquare
@[expose] public section
/-! Six isotropic lines put a strict upper limit on uniform volume positivity. -/
noncomputable section
open Matrix Finset
namespace RA18.Fourth.Spin.Icosa
set_option maxHeartbeats 4000000

def a : ℝ := Real.sqrt ((15 + 3 * Real.sqrt 5) / 10)
def b : ℝ := Real.sqrt ((15 - 3 * Real.sqrt 5) / 10)

def A : Frame (Fin 6) 3 :=
  !![a,b,0; 0,a,b; b,0,a; a,-b,0; 0,a,-b; -b,0,a]
def d : Fin 6 → ℝ := fun _ => 1/6

def plus : Fin 3 ↪ Fin 6 := ⟨![0,1,2],by decide⟩

lemma squares : a^2 + b^2 = 3 ∧ a^2 * b^2 = 9/5 := by
  have hr : Real.sqrt 5 ^ 2 = (5:ℝ) := Real.sq_sqrt (by norm_num)
  unfold a b
  rw [Real.sq_sqrt (by positivity),Real.sq_sqrt (by nlinarith only [hr])]
  constructor <;> nlinarith only [hr]

lemma radial (i : Fin 6) : A i ⬝ᵥ A i = 3 := by
  fin_cases i <;> norm_num [A,dotProduct,Fin.sum_univ_three] <;>
    linarith only [squares.1]

lemma isotropic : R A d = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [R,A,d,Fin.sum_univ_succ,Matrix.one_apply] <;>
    linarith only [squares.1]

lemma balanced : Balanced A d := by
  intro j k
  have h := congrFun (congrFun isotropic j) k
  simp only [R,of_apply, Matrix.one_apply] at h
  simp only [radial]
  simp_rw [show ∀ i, d i * 3 * A i j * A i k = 3 * (d i * A i j * A i k)
    from fun i => by ring]
  rw [← mul_sum,h]
  split <;> norm_num

theorem selection : dominates A plus := by
  intro x
  have hab : 0 ≤ a*b := by unfold a b; positivity
  have h : a*b ≤ 3/2 := by nlinarith only [squares.1,sq_nonneg (a-b)]
  have hx : 0 ≤ (x 0)^2 + (x 1)^2 + (x 2)^2 := by positivity
  norm_num [plus,A,rows,dotProduct,mulVec,Fin.sum_univ_succ]
  nlinarith only [congrArg (fun z => z * ((x 0)^2 + (x 1)^2 + (x 2)^2)) squares.1,
    mul_nonneg (sub_nonneg.mpr h) hx, hx, mul_nonneg hab (sq_nonneg (x 0+x 1+x 2))]

def tensor := XForm (3/5) (3/5) (3/5) 0 0 0 0 0 0

lemma tensor_eq : T A d = tensor := by
  obtain ⟨l,m,n,o,p,q,r,s,t,h⟩ := (T_normal A d balanced).exists_form
  have v (i j) := congrFun (congrFun h i) j
  have hl := v (0,0) (1,1)
  have hm := v (0,0) (2,2)
  have hn := v (1,1) (2,2)
  have ho := v (0,0) (0,1)
  have hp := v (0,0) (0,2)
  have hq := v (0,1) (1,1)
  have hr := v (0,2) (2,2)
  have hs := v (1,1) (1,2)
  have ht := v (1,2) (2,2)
  norm_num [A,d,T,vv,XForm,ixnum,Fin.sum_univ_succ] at hl hm hn ho hp hq hr hs ht
  rw [h]
  unfold tensor
  congr 1 <;> linarith only [hl,hm,hn,ho,hp,hq,hr,hs,ht,squares.2]

lemma traces : let P := tensor - sqr E
    (P*P).trace = 36/5 ∧ (P*P*P).trace = 216/25 := by
  norm_num [trace,tensor,XForm,ixnum,E,flat,sqr,Matrix.one_apply,
    Matrix.mul_apply,Fintype.sum_prod_type,Fin.sum_univ_three]

@[simp] private lemma zero_flat : flat 0 = 0 := rfl

lemma vanish : jordan (G 1) = 0 := by
  ext ⟨i,j⟩ ⟨k,l⟩
  norm_num [jordan,G,U,usq,bvec,dev,flat,mean,trace,Fin.sum_univ_three]

def f (s : ℝ) := 324/25 - 108*s/5 + 9*s^2 - s^3

theorem value (s : ℝ) : objective (T A d) (R A d) s = f s := by
  have hn : Normal tensor := ⟨3/5,3/5,3/5,0,0,0,0,0,0,rfl⟩
  rw [tensor_eq,isotropic]
  simp only [objective,moment1 _ _ hn isSymm_one,moment2 _ _ hn isSymm_one,moment3 _ hn,
    traces.1,traces.2,vanish,mul_zero,trace_zero,det_one]
  norm_num [f,xx,usq,bvec,mean,dev,U,flat,trace,Fin.sum_univ_three,dotProduct]
  ring

theorem obstruction (s : ℝ) (hs : 910433/1000000 ≤ s) (hs' : s ≤ 1) :
    (∀ i, 0 < d i) ∧ (∑ i, d i = 1) ∧ Balanced A d ∧
    objective (T A d) (R A d) s < 0 ∧ dominates A plus := by
  refine ⟨fun i => by norm_num [d],by norm_num [d],balanced,?_,selection⟩
  rw [value,f]
  have h₁ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 910433/1000000) hs 3
  nlinarith only [h₁,hs,mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hs')]

#print axioms value
#print axioms obstruction

end RA18.Fourth.Spin.Icosa
