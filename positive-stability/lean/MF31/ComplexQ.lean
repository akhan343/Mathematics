module
public import MF31.Obstruction
import all MF31.Rank

/-!
# A diagonalizable Q-matrix outside the complex similarity classes of P-matrices

The real three-cycle plus two fixed points is the spectrum singled out by
Hershkowitz and Johnson (1986), §3. This resolves the similarity questions
in Johnson, Smith and Tsatsomeros, Matrix Positivity, §4.4 (4.4.8 and 4.4.10).
The rank-two compression first divides into a real off-diagonal case and a
conjugate off-diagonal case. Only the latter needs the real arc estimate.
-/

@[expose] public section
noncomputable section
namespace MF31.ComplexQ
open Matrix Complex
open scoped ComplexConjugate

variable {n : ℕ}
local notation "T" => Matrix (Fin 2) (Fin 2) ℂ

/-- Strict positivity as a real number. -/
def pos (z : ℂ) := z.im = 0 ∧ 0 < z.re
/-- Complex P-matrix. -/
def P (A : Matrix (Fin n) (Fin n) ℂ) := ∀ S : Finset (Fin n), S.Nonempty → pos (A.principalMinor S)
def W (U : Matrix (Fin n) (Fin 2) ℂ) (V : Matrix (Fin 2) (Fin n) ℂ) (i : (Fin n)) : T :=
  Matrix.of fun j k => V j i * U i k

private theorem compressed {U : Matrix (Fin n) (Fin 2) ℂ} {V : Matrix (Fin 2) (Fin n) ℂ}
    (h : P (1 + U * V)) (S : Finset (Fin n)) : pos (1 + ∑ i ∈ S, W U V i).det := by
  let e : S → (Fin n) := Subtype.val
  have hsum : ∑ i ∈ S, W U V i = V.submatrix id e * U.submatrix e id := by
    rw [← Finset.sum_coe_sort]
    ext j k
    simp only [Matrix.sum_apply,W,of_apply,Matrix.mul_apply,submatrix_apply,id_eq,e]
  have he : pos ((1+U*V).principalMinor S) := by
    by_cases hS : S.Nonempty
    · exact h S hS
    rw [Finset.not_nonempty_iff_eq_empty.mp hS, Matrix.principalMinor_empty]
    simp [pos]
  rw [principalMinor_def] at he
  rw [hsum,det_one_add_mul_comm,←Matrix.submatrix_mul U V e id e Function.bijective_id,
    ←Matrix.submatrix_one e (show Function.Injective e from Subtype.val_injective)]
  exact he

variable (a d b c : (Fin n) → ℂ)
private theorem sum_entries {U : Matrix (Fin n) (Fin 2) ℂ} {V : Matrix (Fin 2) (Fin n) ℂ}
    (h : P (1 + U * V)) {z : ℂ} (he : V * U = !![z, 0; 0, conj z]) :
    ∃ a d b c : (Fin n) → ℂ, (∑ i, a i) = z ∧ (∑ i, d i) = conj z ∧
      (∑ i, b i) = 0 ∧ (∑ i, c i) = 0 ∧ (∀ i, b i * c i = a i * d i) ∧
      ∀ S : Finset (Fin n), pos ((1+∑ i ∈ S, a i)*(1+∑ i ∈ S, d i) -
        (∑ i ∈ S, b i)*(∑ i ∈ S, c i)) := by
  refine ⟨fun i => W U V i 0 0,fun i => W U V i 1 1,fun i => W U V i 0 1,
    fun i => W U V i 1 0, ?_,?_,?_,?_,?_,?_⟩
  · exact congrArg (fun M : T => M 0 0) he
  · exact congrArg (fun M : T => M 1 1) he
  · exact congrArg (fun M : T => M 0 1) he
  · exact congrArg (fun M : T => M 1 0) he
  · intro i; simp [W]; ring
  · intro S; simpa [Matrix.det_fin_two, Matrix.sum_apply] using compressed h S

private theorem conjugate {z : ℂ} (hz : z.im ≠ 0) (ha : (∑ i, a i) = z)
    (hd : (∑ i, d i) = conj z) (hb : (∑ i, b i) = 0) (hc : (∑ i, c i) = 0)
    (hr : ∀ i, b i*c i = a i*d i)
    (hp : ∀ S : Finset (Fin n), pos ((1+∑ i ∈ S, a i)*(1+∑ i ∈ S, d i) -
        (∑ i ∈ S, b i)*(∑ i ∈ S, c i))) (i : (Fin n)) : d i = conj (a i) := by
  have h₁ := (hp {i}).1
  have h₂ := (hp ({i}ᶜ)).1
  have hcmp (f : (Fin n) → ℂ) : (∑ j ∈ ({i}ᶜ : Finset (Fin n)), f j) = (∑ j, f j) - f i := by
    rw [eq_sub_iff_add_eq];simpa using (Finset.sum_compl_add_sum ({i} : Finset (Fin n)) f)
  simp only [hcmp,ha,hd,hb,hc,Finset.sum_singleton] at h₁ h₂
  have ht := congrArg Complex.im (hr i)
  simp only [mul_im,sub_im,add_im,one_im,zero_im,sub_re,add_re,one_re,zero_re,conj_im,conj_re] at h₁ h₂ ht
  have hi : (d i).im + (a i).im = 0 := by linarith
  apply Complex.ext
  · rw [conj_re]
    apply mul_right_cancel₀ hz
    linear_combination -h₂ - (1+z.re)*hi - ht
  · rw [conj_im];linarith

private theorem scalar_data {z : ℂ} (hz : z.im ≠ 0) (ha : (∑ i, a i) = z)
    (hd : (∑ i, d i) = conj z) (hb : (∑ i, b i) = 0) (hc : (∑ i, c i) = 0)
    (hr : ∀ i, b i*c i = a i*d i)
    (hp : ∀ S : Finset (Fin n), pos ((1+∑ i ∈ S, a i)*(1+∑ i ∈ S, d i) -
        (∑ i ∈ S, b i)*(∑ i ∈ S, c i))) :
    (∀ i, b i*c i = (normSq (a i) : ℂ)) ∧
    (∀ i j, (b i*c j + b j*c i).im = 0) ∧
    ∀ S : Finset (Fin n), 0 < 1+2*(∑ i ∈ S, a i).re + normSq (∑ i ∈ S, a i) -
      ((∑ i ∈ S, b i)*(∑ i ∈ S, c i)).re := by
  have hd' : d = fun i => conj (a i) := funext (conjugate a d b c hz ha hd hb hc hr hp)
  subst d
  have he (S : Finset (Fin n)) :
      pos ((normSq (1+∑ i ∈ S, a i) : ℂ) - (∑ i ∈ S, b i)*(∑ i ∈ S, c i)) := by
    rw [← Complex.mul_conj, map_add,map_one,map_sum]
    exact hp S
  have him (S : Finset (Fin n)) : ((∑ i ∈ S, b i)*(∑ i ∈ S, c i)).im = 0 := by
    simpa only [sub_im,ofReal_im,zero_sub,neg_eq_zero] using (he S).1
  refine ⟨fun i => (hr i).trans (Complex.mul_conj _), ?_, ?_⟩
  · intro i j
    have hi := him {i}
    have hj := him {j}
    by_cases hij : i = j
    · subst j; simpa [Finset.sum_singleton,hi] using congrArg (fun x : ℝ => x+x) hi
    have he' := him {i,j}
    simp only [Finset.sum_insert (Finset.notMem_singleton.mpr hij),Finset.sum_singleton,
      add_mul,mul_add,add_im] at hi hj he' ⊢
    linarith
  · intro S
    have h := (he S).2
    simp only [sub_re, ofReal_re,Complex.normSq_apply,add_re,one_re,add_im,one_im] at h ⊢
    linarith

/-- Normalize one nonzero pair to equal positive entries. Reality constraints
then force one common type on all the off-diagonal entries. -/
private theorem scaled_data (h : ∀ i, b i*c i = (normSq (a i) : ℂ))
    (hp : ∀ i j, (b i*c j + b j*c i).im = 0)
    (k : Fin n) (hk : a k ≠ 0) :
    ∃ B C : Fin n → ℂ, (∀ i j, B i * C j = b i*c j) ∧
      ((∀ i, (B i).im = 0 ∧ (C i).im = 0) ∨ ∀ i, C i = conj (B i)) := by
  let d : ℂ := ‖a k‖
  have hd : d ≠ 0 := ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hk)
  have he : b k * c k = d*d := by
    unfold d;rw [h,←ofReal_mul,←sq,Complex.sq_norm]
  let B (i : Fin n) := b i*c k / d
  let C (i : Fin n) := b k*c i / d
  have hh (i j : Fin n) : B i * C j = b i*c j := by
    unfold B C
    field_simp
    linear_combination b i * c j * he
  refine ⟨B,C,hh,?_⟩
  have hs (i : Fin n) : (B i).im + (C i).im = 0 := by
    rw [←add_im,show B i + C i = (b i * c k + b k * c i)/d by unfold B C;ring]
    simp [d,hp]
  have hm (i j : Fin n) : ((B i).re-(C i).re)*(B j).im +
      ((B j).re-(C j).re)*(B i).im = 0 := by
    have e := hp i j
    rw [←hh,←hh,add_im,mul_im,mul_im] at e
    linear_combination -e + (B i).re * hs j + (B j).re * hs i
  by_cases ha : ∀ i, (B i).im = 0
  · exact Or.inl fun i => ⟨ha i, by linarith [hs i,ha i]⟩
  push Not at ha
  obtain ⟨i,hi⟩ := ha
  have he : (B i).re-(C i).re = 0 :=
    (mul_eq_zero.mp (by linarith only [hm i i] :
      ((B i).re-(C i).re)*(B i).im = 0)).resolve_right hi
  right
  intro j
  apply Complex.ext
  · have h₀ := hm i j
    rw [he,zero_mul,zero_add] at h₀
    exact (sub_eq_zero.mp ((mul_eq_zero.mp h₀).resolve_right hi)).symm
  · rw [conj_im]; linarith [hs j]

private theorem inequality (S : Finset (Fin n)) (p q : Fin n → ℝ)
    (hp : ∀ i ∈ S, 0 ≤ p i) (hq : ∀ i ∈ S, 0 ≤ q i)
    (h : ∀ i, p i*q i = normSq (a i)) :
    normSq (∑ i ∈ S, a i) ≤ (∑ i ∈ S, p i)*(∑ i ∈ S, q i) := by
  rw [← Complex.sq_norm]
  have e (i : Fin n) (hi : i ∈ S) : ‖a i‖ = Real.sqrt (p i) * Real.sqrt (q i) := by
    rw [←Real.sqrt_mul (hp i hi), h,←Complex.sq_norm,Real.sqrt_sq (norm_nonneg _)]
  have e' (f : Fin n → ℝ) (hf : ∀ i ∈ S, 0 ≤ f i) :
      (∑ i ∈ S, (Real.sqrt (f i))^2) = ∑ i ∈ S, f i :=
    Finset.sum_congr rfl fun i hi => Real.sq_sqrt (hf i hi)
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) _).trans ?_
  rw [Finset.sum_congr rfl e]
  simpa only [e' p hp,e' q hq] using Finset.sum_mul_sq_le_sq_mul_sq S
    (fun i => Real.sqrt (p i)) (fun i => Real.sqrt (q i))

private theorem real_case (h : ∀ i, b i*c i = (normSq (a i) : ℂ))
    (hr : ∀ i, (b i).im = 0 ∧ (c i).im = 0) (ha : (∑ i, a i).re = -3/2)
    (hf : ∀ S : Finset (Fin n), 0 < 1+2*(∑ i ∈ S, a i).re + normSq (∑ i ∈ S, a i) -
      ((∑ i ∈ S, b i)*(∑ i ∈ S, c i)).re) : False := by
  have he (i : Fin n) : (b i).re*(c i).re = normSq (a i) := by
    simpa [(hr i).1] using congrArg Complex.re (h i)
  have ht (S : Finset (Fin n)) (t : ℝ) (ht : t*t = 1)
      (hp : ∀ i ∈ S, 0 ≤ t*(b i).re) (hq : ∀ i ∈ S, 0 ≤ t*(c i).re) :
      -1 < 2*(∑ i ∈ S, a i).re := by
    have hi := inequality a S _ _ hp hq (fun i => by
      rw [←he i];linear_combination (b i).re * (c i).re * ht)
    rw [←Finset.mul_sum,←Finset.mul_sum,mul_mul_mul_comm,ht,one_mul,
      ←Complex.re_sum,←Complex.re_sum] at hi
    have hg := hf S
    have hb : (∑ i ∈ S, b i).im = 0 := by simp [fun i => (hr i).1]
    rw [mul_re,hb] at hg
    linarith
  let S := Finset.univ.filter fun i => 0 ≤ (b i).re ∧ 0 ≤ (c i).re
  have h₁ := ht S 1 (by norm_num)
    (fun i hi => by simpa using (Finset.mem_filter.mp hi).2.1)
    (fun i hi => by simpa using (Finset.mem_filter.mp hi).2.2)
  have hs (i : Fin n) (hi : i ∈ Sᶜ) : (b i).re ≤ 0 ∧ (c i).re ≤ 0 := by
    have hg : 0 ≤ (b i).re*(c i).re := (he i).symm ▸ normSq_nonneg _
    simp only [S,Finset.mem_compl,Finset.mem_filter,Finset.mem_univ,true_and] at hi
    exact (mul_nonneg_iff.mp hg).resolve_left hi
  have h₂ := ht Sᶜ (-1) (by norm_num)
    (fun i hi => by simpa using (hs i hi).1) (fun i hi => by simpa using (hs i hi).2)
  rw [←Finset.sum_compl_add_sum S a,add_re] at ha
  linarith


private def plane (x y : ℂ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![x.re+y.re,y.im-x.im;x.im+y.im,x.re-y.re]

private theorem plane_sum (S : Finset (Fin n)) :
    (∑ i ∈ S, plane (a i) (b i)) = plane (∑ i ∈ S, a i) (∑ i ∈ S, b i) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [plane,Matrix.sum_apply,Finset.sum_add_distrib,Finset.sum_sub_distrib]

private theorem plane_det (x y : ℂ) : (plane x y).det = normSq x - normSq y := by
  simp [plane,det_fin_two,Complex.normSq_apply]
  ring

private theorem plane_trace (x y : ℂ) : (plane x y).trace = 2*x.re := by
  simp [plane,trace_fin_two]
  ring

private theorem paired_case {z : ℂ} (hx : z.re = -3/2) (hy : z.im^2 = 3/4)
    (ha : (∑ i, a i) = z) (hb : (∑ i, b i) = 0)
    (h : ∀ i, b i*conj (b i) = (normSq (a i) : ℂ))
    (hf : ∀ S : Finset (Fin n), 0 < 1+2*(∑ i ∈ S, a i).re + normSq (∑ i ∈ S, a i) -
      ((∑ i ∈ S, b i)*(∑ i ∈ S, conj (b i))).re) : False := by
  apply RankTwo.normalize Arc.cut_bound (fun i => plane (a i) (b i)) _
    (r:=1) (x:=-1/2) (y:=z.im) zero_lt_one (by norm_num) (by intro hi;rw [hi] at hy;norm_num at hy)
    (by rw [hy]; norm_num)
  · rw [plane_sum,plane_trace,ha,hx];norm_num
  · rw [plane_sum,plane_det,ha,hb,normSq_zero,sub_zero,Complex.normSq_apply,hx]
    linarith
  · intro S
    specialize hf S
    rw [←map_sum, Complex.mul_conj, ofReal_re] at hf
    rw [plane_sum,plane_trace,plane_det]
    linarith
  · intro i
    rw [plane_det,sub_eq_zero]
    exact (Complex.ofReal_injective (by rw [←h i,mul_conj] :
      (normSq (a i):ℂ) = normSq (b i)))

/-- Multiplicities one for each nonreal cube root, arbitrary fixed multiplicity. -/
theorem exclude {U : Matrix (Fin n) (Fin 2) ℂ} {V : Matrix (Fin 2) (Fin n) ℂ}
    {z : ℂ} (hx : z.re = -3/2) (hy : z.im^2 = 3/4)
    (he : V * U = !![z, 0; 0, conj z]) : ¬P (1 + U * V) := by
  intro h
  obtain ⟨a,d,b,c,ha,hd,hb,hc,hr,hp⟩ := sum_entries h he
  have hz : z.im ≠ 0 := by intro hi;rw [hi] at hy;norm_num at hy
  obtain ⟨hr',hp',hf⟩ := scalar_data a d b c hz ha hd hb hc hr hp
  obtain ⟨k,hk⟩ : ∃ k, a k ≠ 0 := by
    by_contra! hg
    apply hz
    rw [←ha]
    simp [hg]
  obtain ⟨B,C,hBC,hrc⟩ := scaled_data a b c hr' hp' k hk
  have hrc' (i : Fin n) : B i*C i = (normSq (a i) : ℂ) := (hBC i i).trans (hr' i)
  have hsum (S : Finset (Fin n)) : (∑ i ∈ S, B i)*(∑ i ∈ S, C i) =
      (∑ i ∈ S, b i)*(∑ i ∈ S, c i) := by
    simp only [Finset.sum_mul,Finset.mul_sum,hBC]
  have hf' (S : Finset (Fin n)) : 0 < 1+2*(∑ i ∈ S, a i).re + normSq (∑ i ∈ S, a i) -
      ((∑ i ∈ S, B i)*(∑ i ∈ S, C i)).re := by rw [hsum];exact hf S
  rcases hrc with e|e
  · exact real_case a B C hrc' e (by rw [ha,hx]) hf'
  have he : C = fun i => conj (B i) := funext e
  subst C
  have hb' : (∑ i, B i) = 0 := by
    have hu := hsum Finset.univ
    rw [←map_sum,hb,zero_mul,mul_conj] at hu
    exact normSq_eq_zero.mp (ofReal_eq_zero.mp hu)
  exact paired_case a B hx hy ha hb' hrc' hf'


open Polynomial

local notation "Five" => Matrix (Fin 5) (Fin 5) ℂ
local notation "FiveR" => Matrix (Fin 5) (Fin 5) ℝ

/-- A real permutation, one three-cycle and two fixed points. -/
def exampleR : FiveR :=
  !![0,1,0,0,0;0,0,1,0,0;1,0,0,0,0;0,0,0,1,0;0,0,0,0,1]

private def z : ℂ := ⟨-3/2,Real.sqrt 3/2⟩
private def u : Matrix (Fin 5) (Fin 2) ℂ := !![1,0;0,1;0,0;0,0;0,0]
private def v : Matrix (Fin 2) (Fin 5) ℂ := !![z,0,0,0,0;0,conj z,0,0,0]
private def vals : Fin 5 → ℂ := ![1+z,1+conj z,1,1,1]

private theorem uv : 1 + u * v = diagonal vals := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [u,v,vals]

private theorem vu : v * u = !![z,0;0,conj z] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [u,v,Matrix.mul_apply, Fin.sum_univ_succ]

private theorem exclude_diag (S R : Five) (hr : S*R = 1) (hs : R*S = 1) :
    ¬P (S * diagonal vals * R) := by
  have hx : z.re = -3/2 := rfl
  have hy : z.im^2 = 3/4 := by
    change (Real.sqrt 3/2)^2 = 3/4
    rw [div_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    norm_num
  have h : (v * R) * (S * u) = !![z,0;0,conj z] := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc R,hs, Matrix.one_mul,vu]
  rw [←uv, Matrix.mul_add,Matrix.add_mul, Matrix.mul_one,hr,←Matrix.mul_assoc S u,
    Matrix.mul_assoc (S*u)]
  exact exclude hx hy h

private def Q : Five := !![1,1,1,0,0;1+z,1+conj z,1,0,0;1+conj z,1+z,1,0,0;
  0,0,0,1,0;0,0,0,0,1]
private def Q' : Five := !![1/3,(1+conj z)/3,(1+z)/3,0,0;1/3,(1+z)/3,(1+conj z)/3,0,0;
  1/3,1/3,1/3,0,0;0,0,0,1,0;0,0,0,0,1]

private theorem omega_add : (1+z)+(1+conj z) = -1 := by
  apply Complex.ext <;> simp [z]; ring

private theorem omega_mul : (1+z)*(1+conj z) = 1 := by
  apply Complex.ext <;> simp [z] <;>
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]


private theorem omega_sq : (1+z)^2 = 1+conj z := by
  linear_combination (1+z-1)*omega_add - omega_mul

private theorem omega_sq' : (1+conj z)^2 = 1+z := by
  linear_combination (1+conj z-1)*omega_add - omega_mul

set_option maxHeartbeats 1200000 in
private theorem inverse : Q' * Q = 1 := by
  have e := omega_add
  have f := omega_mul
  have g := omega_sq
  have g' := omega_sq'
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Q',Q,Matrix.mul_apply,Fin.sum_univ_succ]
  all_goals first | ring1 | linear_combination (e*1/3) | linear_combination (2/3)*f |
    linear_combination (e+g+g')*1/3

set_option maxHeartbeats 1200000 in
private theorem diagonalize : (exampleR.map (algebraMap ℝ ℂ)) * Q = Q * diagonal vals := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Q,vals,exampleR,Matrix.mul_apply,Fin.sum_univ_succ]
  all_goals first | linear_combination -omega_sq | linear_combination -omega_sq' |
    linear_combination -omega_mul


private theorem diagonal_equiv : exampleR.map (algebraMap ℝ ℂ) = Q * diagonal vals * Q' := by
  rw [←diagonalize,Matrix.mul_assoc,mul_eq_one_comm.mp inverse, Matrix.mul_one]

/-- Even a complex change of basis cannot produce a P-matrix. -/
theorem no_similarity (S R : Five) (hr : S*R = 1) (hs : R*S = 1) :
    ¬P (S * exampleR.map (algebraMap ℝ ℂ) * R) := by
  have h₁ : S * Q * (Q' * R) = 1 := by
    rw [←Matrix.mul_assoc,Matrix.mul_assoc S, mul_eq_one_comm.mp inverse,Matrix.mul_one,hr]
  have h₂ : Q' * R * (S * Q) = 1 := by
    rw [←Matrix.mul_assoc,Matrix.mul_assoc Q', hs,Matrix.mul_one,inverse]
  rw [diagonal_equiv, ←Matrix.mul_assoc S, ← Matrix.mul_assoc S, Matrix.mul_assoc _ Q']
  exact exclude_diag _ _ h₁ h₂

theorem diagonalizable :
    ∃ (S R : Five) (d : Fin 5 → ℂ), S*R = 1 ∧ R*S = 1 ∧
      exampleR.map (algebraMap ℝ ℂ) = S * diagonal d * R :=
  ⟨Q,Q',vals,mul_eq_one_comm.mp inverse,inverse,diagonal_equiv⟩

private theorem poly_pair : (X+C (1+z))*(X+C (1+conj z)) = (X^2-X+1 : ℂ[X]) := by
  have a := congrArg (C : ℂ →+* ℂ[X]) omega_add
  have b := congrArg (C : ℂ →+* ℂ[X]) omega_mul
  rw [map_add C (1+z), map_neg, map_one] at a
  rw [map_mul, map_one] at b
  linear_combination X*a+b

theorem reflected : (-exampleR).charpoly = (X^3+1)*(X+1)^2 := by
  apply Polynomial.map_injective Complex.ofRealHom Complex.ofReal_injective
  rw [← Matrix.charpoly_map]
  have e : (-exampleR).map Complex.ofRealHom = -(exampleR.map (algebraMap ℝ ℂ)) := by
    ext i j; simp
  rw [e,diagonal_equiv, ← Matrix.neg_mul, Matrix.charpoly_mul_comm,
    Matrix.mul_neg, ←Matrix.mul_assoc Q' Q, inverse,Matrix.one_mul,
    Matrix.diagonal_neg,Matrix.charpoly_diagonal]
  simp [Fin.prod_univ_succ,vals]
  have h := poly_pair
  simp only [map_add, map_one] at h
  linear_combination (X+1)^3 * h

theorem coeff_pos (k : ℕ) (hk : k ≤ 5) : 0 < (-exampleR).charpoly.coeff k := by
  have e : (X^3+1)*(X+1)^2 = (X^5+C 2*X^4+X^3+X^2+C 2*X+1 : ℝ[X]) := by
    rw [show C 2 = (2 : ℝ[X]) by simpa using map_ofNat (C : ℝ →+* ℝ[X]) 2]; ring
  rw [reflected,e]
  interval_cases k <;> norm_num [Polynomial.coeff_add,Polynomial.coeff_X_pow,
      Polynomial.coeff_C_mul,Polynomial.coeff_one,Polynomial.coeff_X]

theorem counterexample : ∃ A : FiveR,
    (∀ k : ℕ, k ≤ 5 → 0 < (-A).charpoly.coeff k) ∧
    (∃ (S R : Five) (d : Fin 5 → ℂ), S*R = 1 ∧ R*S = 1 ∧
      A.map (algebraMap ℝ ℂ) = S * diagonal d * R) ∧
    (∀ S R : Five, S*R = 1 → R*S = 1 → ¬P (S * A.map (algebraMap ℝ ℂ) * R)) :=
  ⟨exampleR,coeff_pos,diagonalizable,no_similarity⟩

#print axioms MF31.ComplexQ.counterexample
#print axioms MF31.ComplexQ.exclude
#print axioms MF31.ComplexQ.no_similarity
#print axioms MF31.ComplexQ.diagonalizable
#print axioms MF31.ComplexQ.coeff_pos

end MF31.ComplexQ
end
