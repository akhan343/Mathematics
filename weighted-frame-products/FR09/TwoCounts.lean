module
public import FR09.TwoData

/-!
# Intersection numbers of the two orientations

A skew core gives a tournament. Its sign matrix has zero row sums and
row Gram matrix n I - J. Interpolating a test function bilinearly away
from the diagonal relation reduces the intersection sum to these moments.
-/
@[expose] public section
noncomputable section
namespace FR09.Two
open Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def rel (W : Matrix ι ι ℂ) (x y : ι) : Fin 3 :=
  if x = y then 0 else if W x y = Complex.I then 1 else 2

omit [Fintype ι] in
theorem rel_zero (W : Matrix ι ι ℂ) (x y : ι) :
    rel W x y = 0 ↔ x = y := by
  unfold rel
  split_ifs <;> simp_all

private lemma negI_ne : -Complex.I ≠ Complex.I := by
  intro e
  have h := congrArg Complex.im e
  norm_num at h

variable {W : Matrix ι ι ℂ} {m : ℕ}

theorem rel_rev (h : SkewCore W) (x y : ι) : rel W y x = rev (rel W x y) := by
  by_cases hx : x = y
  · simp [hx,rel,rev]
  have hy : W y x = star (W x y) :=
    (congrFun (congrFun h.herm y) x).symm
  rcases h.signs x y hx with he|he
  · simp [rel,hx,Ne.symm hx,hy,he,negI_ne]
    decide
  · simp [rel,hx,Ne.symm hx,hy,he,negI_ne]
    decide

private def val (i : Fin 3) : ℂ :=
  if i = 0 then 0 else if i = 1 then 1 else -1

private lemma val_rel (h : SkewCore W) (x y : ι) :
    val (rel W x y) = -Complex.I * W x y := by
  by_cases hx : x = y
  · simp [hx,h.diag,rel,val]
  rcases h.signs x y hx with he|he <;> simp [val,rel,hx,he,negI_ne]

private lemma val_sum (h : SkewCore W) (x : ι) :
    ∑ z, val (rel W x z) = 0 := by
  have e := congrFun (congrFun h.rows x) x
  simp [Matrix.mul_apply,allOne] at e
  simp only [val_rel h,← Finset.mul_sum,e,mul_zero]

private lemma val_product (h : SkewCore W) (x y : ι) :
    (∑ z, val (rel W x z) * val (rel W y z)) =
      (Fintype.card ι : ℂ) * (if rel W x y = 0 then 1 else 0) - 1 := by
  have he (z : ι) : val (rel W x z) * val (rel W y z) = W x z * W z y := by
    have hv : star (val (rel W y z)) = val (rel W y z) := by
      unfold val
      split_ifs <;> simp
    have hz : W z y = star (W y z) :=
      (congrFun (congrFun h.herm z) y).symm
    rw [← hv,val_rel h,val_rel h,hz,star_mul']
    simp only [star_neg,Complex.star_def,Complex.conj_I,neg_neg]
    rw [mul_mul_mul_comm,neg_mul,Complex.I_mul_I,neg_neg,one_mul]
  simp only [he,← Matrix.mul_apply,h.square,Matrix.sub_apply,Matrix.smul_apply,
    smul_eq_mul,Matrix.one_apply,allOne,Matrix.of_apply,rel_zero]

-- The four values on the two nonzero relations determine a bilinear polynomial.
private def const (f : Fin 3 → Fin 3 → ℂ) := (f 1 1 + f 1 2 + f 2 1 + f 2 2) / 4
private def left (f : Fin 3 → Fin 3 → ℂ) := (f 1 1 + f 1 2 - f 2 1 - f 2 2) / 4
private def right (f : Fin 3 → Fin 3 → ℂ) := (f 1 1 - f 1 2 + f 2 1 - f 2 2) / 4
private def cross (f : Fin 3 → Fin 3 → ℂ) := (f 1 1 - f 1 2 - f 2 1 + f 2 2) / 4
private def poly (f : Fin 3 → Fin 3 → ℂ) (i j : Fin 3) :=
  const f + left f * val i + right f * val j + cross f * (val i * val j)

private lemma interpolate (f : Fin 3 → Fin 3 → ℂ) (i j : Fin 3) :
    f i j = poly f i j +
      (if i = 0 then f i j - poly f i j else 0) +
      (if j = 0 then (if i = 0 then 0 else f i j - poly f i j) else 0) := by
  fin_cases i <;> fin_cases j <;>
    norm_num [poly,val,const,left,right,cross] <;> ring

private lemma poly_sum (h : SkewCore W) (x y : ι) (f : Fin 3 → Fin 3 → ℂ) :
    (∑ z, poly f (rel W x z) (rel W y z)) =
      (Fintype.card ι : ℂ) * const f +
        cross f * ((Fintype.card ι : ℂ) * (if rel W x y = 0 then 1 else 0) - 1) := by
  simp only [poly,Finset.sum_add_distrib,← Finset.mul_sum,val_product h,val_sum h,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_zero,add_zero]


private lemma table (m : ℕ) (t : Fin 3) (f : Fin 3 → Fin 3 → ℂ) :
    ((4*m+3 : ℕ) : ℂ) * const f +
      cross f * (((4*m+3 : ℕ) : ℂ) * (if t = 0 then 1 else 0) - 1) +
      (f 0 (rev t) - poly f 0 (rev t)) +
      (if t = 0 then 0 else f t 0 - poly f t 0) =
      ∑ i, ∑ j, (count m t i j : ℂ) * f i j := by
  have hr1 : rev 1 = 2 := by decide
  have hr2 : rev 2 = 1 := by decide
  have hr0 : rev 0 = 0 := by decide
  fin_cases t <;>
    norm_num [Fin.sum_univ_three,count,hr1,hr2,hr0,poly,const,left,right,cross,val] <;>
    ring

/-- Test-function form of the intersection table for a skew core. -/
theorem intersection (h : SkewCore W) (hc : Fintype.card ι = 4*m+3) (x y : ι)
    (f : Fin 3 → Fin 3 → ℂ) :
    (∑ z, f (rel W x z) (rel W y z)) =
      ∑ i, ∑ j, (count m (rel W x y) i j : ℂ) * f i j := by
  have e : rel W x x = 0 := (rel_zero W _ _).mpr rfl
  have e' : rel W y y = 0 := (rel_zero W _ _).mpr rfl
  conv_lhs =>
    arg 2
    ext z
    rw [interpolate f]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,poly_sum h, hc]
  have u (i j : ι) (b c : ℂ) :
      (if rel W i j = 0 then b else c) = (if i = j then b else c) := by
    simp [rel_zero]
  simp only [u, Finset.sum_ite_eq,Finset.mem_univ,ite_true,e,e',rel_rev h x y]
  simpa only [u] using table m (rel W x y) f

#print axioms intersection

end FR09.Two

