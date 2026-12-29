module
public import FR11.RotationFinite

/-! # A sharp twelve-output circle-equivariant family -/

@[expose] public section
noncomputable section
namespace FR11.Rotation.Example
open Complex
open scoped ComplexConjugate

private theorem cancel (t s : ℝ) (A B X Z : ℂ) (hA : conj A = A) (hB : conj B = B)
    (hX : conj X = -X) (hn : A ≠ 0) (ht : t*s = 0) (hz : Z = t*X + s*A)
    (h : (-(t:ℂ)^2 + I*A)*Z^2 + s*B*A*Z + B^2*X^2 = 0) : Z = 0 := by
  have hzz : conj Z ^ 2 = Z^2 := by
    rw [hz,map_add,map_mul,map_mul,conj_ofReal,conj_ofReal,hX,hA]
    rcases mul_eq_zero.mp ht with ht|hs
    · simp [ht]
    · simp [hs]
  have hsz : (s:ℂ)*B*A*conj Z = s*B*A*Z := by
    rcases mul_eq_zero.mp ht with ht|hs
    · simp [hz,ht,hA]
    · simp [hs]
  have he := congrArg (starRingEnd ℂ) h
  simp only [map_add,map_mul,map_neg,map_pow,conj_ofReal,conj_I,map_zero,hA,hB,hX,hzz,hsz] at he
  have hv : 2*I*A*Z^2 = 0 := by linear_combination h - he
  exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hv).resolve_left
    (mul_ne_zero (mul_ne_zero (by norm_num) I_ne_zero) hn))

private theorem kill (t s : ℝ) (a b x y z : ℂ)
    (ha : a ≠ 0) (hb : b ≠ 0) (ht : t*s = 0) (hx : (conj a * x).re = 0)
    (h₁ : t*x + s*a - conj b*z = 0)
    (h₂ : t*y + s*b + a*x + I*(conj a*z) = 0)
    (h₃ : t*z + a*y + b*x = 0)
    (h₄ : a*z + b*y = 0) : z = 0 := by
  have hv : (-(t:ℂ)^2 + I*(conj a*a))*z^2 + s*b*a*z + b^2*x^2 = 0 := by
    apply (mul_eq_zero.mp (show b * _ = (0 : ℂ) from ?_)).resolve_left hb
    linear_combination a*z*b*h₂ + (b*x-t*z)*b*h₃ - (a*b*x)*h₄
  let A := conj a*a
  let B := conj b*b
  let X := conj a*x
  let Z := conj a*conj b*z
  have hA : conj A = A := by simp [A,mul_comm]
  have hB : conj B = B := by simp [B,mul_comm]
  have hX : conj X = -X := by
    apply Complex.ext
    · simp [show X.re = 0 from hx]
    · simp
  have hn : A ≠ 0 := mul_ne_zero (by simpa using ha) ha
  have hz : Z = t*X + s*A := by
    unfold Z X A
    linear_combination -conj a * h₁
  have h : (-(t:ℂ)^2 + I*A)*Z^2 + s*B*A*Z + B^2*X^2 = 0 := by
    unfold Z X A B
    linear_combination (conj a)^2*(conj b)^2 * hv
  exact (mul_eq_zero.mp (cancel t s A B X Z hA hB hX hn ht hz h)).resolve_left
    (mul_ne_zero (by simpa using ha) (by simpa using hb))

private theorem left (t s : ℝ) (a b x y z : ℂ)
    (ht : t*s = 0) (hx : (conj a * x).re = 0)
    (h₁ : t*x + s*a - conj b*z = 0)
    (h₂ : t*y + s*b + a*x + I*(conj a*z) = 0)
    (h₃ : t*z + a*y + b*x = 0)
    (h₄ : a*z + b*y = 0) :
    (t = 0 ∧ a = 0 ∧ b = 0) ∨ (s = 0 ∧ x = 0 ∧ y = 0 ∧ z = 0) := by
  by_cases hb : b = 0
  · subst b
    by_cases ha : a = 0
    · subst a
      by_cases ht' : t = 0
      · exact Or.inl ⟨ht',rfl,rfl⟩
      simp [ht'] at ht h₁ h₂ h₃
      exact Or.inr ⟨ht,h₁,h₂,h₃⟩
    have hz : z = 0 := by simpa [ha] using h₄
    subst z
    have hy : y = 0 := by simpa [ha] using h₃
    subst y
    have hx' : x = 0 := by simpa [ha] using h₂
    subst x
    have hs : s = 0 := by simpa [ha] using h₁
    exact Or.inr ⟨hs,rfl,rfl,rfl⟩
  by_cases ha : a = 0
  · subst a
    have hy : y = 0 := by simpa [hb] using h₄
    subst y
    have hs : s = 0 := by simpa [hb] using h₂
    have he : (t^2 + Complex.normSq b : ℝ) ≠ 0 :=
      (add_pos_of_nonneg_of_pos (sq_nonneg _) (Complex.normSq_pos.mpr hb)).ne'
    have hz : z = 0 := by
      apply (mul_eq_zero.mp (show ((t^2 + Complex.normSq b : ℝ):ℂ) * z = 0 from ?_)).resolve_left
        (by exact_mod_cast he)
      rw [ofReal_add,ofReal_pow,Complex.normSq_eq_conj_mul_self]
      linear_combination t*h₃ - b*h₁
    subst z
    have hx' : x = 0 := by simpa [hb] using h₃
    exact Or.inr ⟨hs,hx',rfl,rfl⟩
  have hz := kill t s a b x y z ha hb ht hx h₁ h₂ h₃ h₄
  subst z
  have hy : y = 0 := by simpa [hb] using h₄
  subst y
  have hx' : x = 0 := by simpa [hb] using h₃
  subst x
  have hs : s = 0 := by simpa [ha] using h₁
  exact Or.inr ⟨hs,rfl,rfl,rfl⟩

open Fan
set_option maxHeartbeats 2400000

def a (u : Vec 7) : ℂ := ⟨u 1,u 2⟩
def b (u : Vec 7) : ℂ := ⟨u 3,u 4⟩
def c (u : Vec 7) : ℂ := ⟨u 5,u 6⟩

def pack (r s : ℝ) (A B C D E : ℂ) : Vec 12 :=
  ![r,s,A.re,A.im,B.re,B.im,C.re,C.im,D.re,D.im,E.re,E.im]

def F (u v : Vec 7) : Vec 12 :=
  pack (u 0 * v 0) (conj (a u) * a v).re
    (u 0*a v + v 0*a u - conj (b u)*c v - conj (b v)*c u)
    (u 0*b v + v 0*b u + a u*a v + I*(conj (a u)*c v + conj (a v)*c u))
    (u 0*c v + v 0*c u + a u*b v + b u*a v)
    (a u*c v + c u*a v + b u*b v) (c u*c v)

theorem comm (u v : Vec 7) : F u v = F v u := by
  funext j
  fin_cases j <;> simp [F,pack,a,b,c] <;> ring

theorem add (u v w : Vec 7) : F (u+v) w = F u w + F v w := by
  funext j
  fin_cases j <;> simp [F,pack,a,b,c] <;> ring

theorem scale (r : ℝ) (u v : Vec 7) : F (r • u) v = r • F u v := by
  funext j
  fin_cases j <;> simp [F,pack,a,b,c] <;> ring

private theorem coords {u : Vec 7} (ht : u 0 = 0) (ha : a u = 0)
    (hb : b u = 0) (hc : c u = 0) : u = 0 := by
  funext j
  fin_cases j
  · exact ht
  · exact congrArg Complex.re ha
  · exact congrArg Complex.im ha
  · exact congrArg Complex.re hb
  · exact congrArg Complex.im hb
  · exact congrArg Complex.re hc
  · exact congrArg Complex.im hc

private theorem unpack {r s : ℝ} {A B C D E : ℂ} (h : pack r s A B C D E = 0) :
    r = 0 ∧ s = 0 ∧ A = 0 ∧ B = 0 ∧ C = 0 ∧ D = 0 ∧ E = 0 :=
  ⟨congrFun h 0,congrFun h 1,Complex.ext (congrFun h 2) (congrFun h 3),
    Complex.ext (congrFun h 4) (congrFun h 5),Complex.ext (congrFun h 6) (congrFun h 7),
    Complex.ext (congrFun h 8) (congrFun h 9),Complex.ext (congrFun h 10) (congrFun h 11)⟩

private theorem zero_left (u v : Vec 7) (h : F u v = 0) (hu : c u = 0) : u = 0 ∨ v = 0 := by
  obtain ⟨ht,hx,h₁,h₂,h₃,h₄,_⟩ := unpack h
  simp only [hu,mul_zero,zero_mul,add_zero,sub_zero] at h₁ h₂ h₃ h₄
  rcases left (u 0) (v 0) (a u) (b u) (a v) (b v) (c v) ht hx h₁ h₂ h₃ h₄ with
    ⟨ht,ha,hb⟩|⟨ht,ha,hb,hc⟩
  · exact Or.inl (coords ht ha hb hu)
  · exact Or.inr (coords ht ha hb hc)

theorem nonsingular (u v : Vec 7) (h : F u v = 0) : u = 0 ∨ v = 0 := by
  obtain ⟨_,_,_,_,_,_,h₆⟩ := unpack h
  rcases mul_eq_zero.mp h₆ with hu|hv
  · exact zero_left u v h hu
  · exact (zero_left v u ((comm v u).trans h) hv).symm

def family := matrices F

theorem retrieves : Retrieves family := matrices_retrieves comm add scale nonsingular

theorem hermitian : ∀ j, (family j).IsHermitian := matrices_hermitian comm

theorem apply_F (u v : Vec 7) : B family u v = F u v :=
  funext (matrices_apply comm add scale u v)

#print axioms retrieves
#print axioms hermitian

def M : InputMatrix :=
  !![0,0,0,0,0,0,0;
     0,0,-1,0,0,0,0;
     0,1,0,0,0,0,0;
     0,0,0,0,-2,0,0;
     0,0,0,2,0,0,0;
     0,0,0,0,0,0,-3;
     0,0,0,0,0,3,0]

theorem skew : M.transpose = -M := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [M]

theorem ne : M ≠ 0 := fun h => one_ne_zero (congrArg (fun X : InputMatrix => X 2 1) h)

def T (u : Vec 7) : Vec 7 := ![0,-u 2,u 1,-2*u 4,2*u 3,-3*u 6,3*u 5]

theorem M_apply (u : Vec 7) : M.mulVecLin u = T u := by
  funext j
  fin_cases j <;> norm_num [Matrix.mulVec,dotProduct,Fin.sum_univ_succ,M,T]

def S : Module.End ℝ (Vec 12) where
  toFun u := ![0,0,-u 3,u 2,-2*u 5,2*u 4,-3*u 7,3*u 6,-4*u 9,4*u 8,-6*u 11,6*u 10]
  map_add' u v := by funext j; fin_cases j <;> simp <;> ring
  map_smul' r u := by funext j; fin_cases j <;> simp <;> ring

theorem equivariant : Equivariant family M.mulVecLin S := by
  intro u v
  rw [apply_F,apply_F,apply_F,M_apply,M_apply]
  funext j
  fin_cases j <;> simp [F,pack,a,b,c,S,T] <;> ring

def rotating (m : ℕ) : Prop :=
  ∃ (A : Family ℝ 7 m) (J : InputMatrix) (K : Module.End ℝ (Vec m)),
    (∀ i, (A i).IsHermitian) ∧ Retrieves A ∧ J.transpose = -J ∧ J ≠ 0 ∧ Equivariant A J.mulVecLin K

theorem sharp : IsLeast {m | rotating m} 12 := by
  refine ⟨⟨family,M,S,hermitian,retrieves,skew,ne,equivariant⟩,?_⟩
  rintro m ⟨A,J,K,hs,hr,hj,hn,he⟩
  exact lower hs hr hj hn he

#print axioms equivariant
#print axioms sharp

private def good (u v : Vec 7) : Prop :=
  F u v 0 ∈ ({-1,0,1} : Set ℝ) ∧
  F u v 1 ∈ ({-1,0,1} : Set ℝ) ∧
  F u v 2 ∈ ({-1,0,1} : Set ℝ) ∧
  F u v 3 ∈ ({-1,0,1} : Set ℝ) ∧
  F u v 4 ∈ ({-1,0,1} : Set ℝ) ∧
  F u v 5 ∈ ({-1,0,1} : Set ℝ) ∧
  F u v 6 ∈ ({-1,0,1} : Set ℝ) ∧
  F u v 7 ∈ ({-1,0,1} : Set ℝ) ∧
  F u v 8 ∈ ({-1,0,1} : Set ℝ) ∧
  F u v 9 ∈ ({-1,0,1} : Set ℝ) ∧
  F u v 10 ∈ ({-1,0,1} : Set ℝ) ∧
  F u v 11 ∈ ({-1,0,1} : Set ℝ)

set_option maxHeartbeats 8000000 in
private theorem basis_good (i j : Fin 7) :
    good (Pi.single i 1) (Pi.single j 1) := by
  fin_cases i <;> fin_cases j <;> norm_num [good,F,pack,a,b,c,Pi.single_apply]

theorem entries (k : Fin 12) (i j : Fin 7) : family k i j ∈ ({-1,0,1} : Set ℝ) := by
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀,h₁₁⟩ := basis_good i j
  change F (Pi.single i 1) (Pi.single j 1) k ∈ _
  fin_cases k <;> assumption

#print axioms entries

end FR11.Rotation.Example
