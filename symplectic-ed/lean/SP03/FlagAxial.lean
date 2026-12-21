module
public import SP03.FlagZeros

/-! Coordinate form of the differential on an extension locus. The endomorphism lifts can prescribe arbitrary coefficients in one argument. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Flags
open Matrix Pencil
variable {m n : ℕ} {U Z : ComplexMat m}

open Module
abbrev Table (n : ℕ) := Idx n → Idx n → ℂ
abbrev ax (i : Idx n) : Space n := Pi.single i 1

def response (A : ComplexMat n) (H : EndSpace n) (i j : Idx n) :=
  form A (H (ax i)) (ax j)

def both (A : ComplexMat n) (H K : EndSpace n) (i j : Idx n) :=
  form A (H (ax i)) (ax j) + form A (ax i) (K (ax j))

theorem on_coord {s : Finset (Idx n)} {f : Space n → ℂ}
    (a : ∀ u v, f (u+v)=f u + f v) (b : ∀ c : ℂ, ∀ x, f (c • x)=c*f x)
    (e : ∀ i ∈ s, f (ax i)=0) (x) (hx : x ∈ coord s) : f x=0 := by
  let g : Space n →ₗ[ℂ] ℂ := { toFun := f, map_add' := a, map_smul' := b }
  have q : x = ∑ i : Idx n, x i • ax i := by
    ext j; simp [ax,Finset.sum_apply,Pi.single_apply]
  change g x=0
  rw [q,map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [map_smul]
  by_cases h : i ∈ s
  · change x i * f (ax i) = 0
    rw [e i h,mul_zero]
  · rw [hx i h,zero_smul]

theorem tangent_coord (A : ComplexMat n) (H K : EndSpace n) (s t : Finset (Idx n)) :
    tangent A (coord s) (coord t) H K ↔ ∀ i ∈ s, ∀ j ∈ t, both A H K i j=0 := by
  constructor
  · intro h i a j b
    exact h _ ((coord_axis _ _).mpr a) _ ((coord_axis _ _).mpr b)
  intro h x a y b
  refine on_coord (f:=fun u => form A (H u) y + form A u (K y)) ?_ ?_ ?_ x a
  · intros; rw [map_add,form_add_left,form_add_left]; ring
  · intros; rw [map_smul,form_smul_left,form_smul_left,mul_add]
  intro i hi
  refine on_coord (f:=fun v => form A (H (ax i)) v + form A (ax i) (K v))
    ?_ ?_ (h i hi) y b
  · intros; rw [map_add,form_add_right,form_add_right]; ring
  · intros; rw [map_smul,form_smul_right,form_smul_right,mul_add]

theorem axis_left (A : ComplexMat n) (v : Space n) (i : Idx n) :
    form A (ax i) v = ∑ k, A i k * v k := by
  simp [ax,form,Pi.single_apply]

theorem axis_right (A : ComplexMat n) (v : Space n) (i : Idx n) :
    form A v (ax i) = ∑ k, v k * A k i := by
  simp [ax,form,Pi.single_apply]

theorem jd_skew (d : Fin n → ℂ) : (jd d)ᵀ = -jd d := by
  conv_lhs => rw [jd,transpose_mul,std_transpose,paired_diag,diagonal_transpose]
  rw [← paired_diag,Matrix.mul_neg,← jd_commute]

theorem both_eq {A : ComplexMat n} (a : Aᵀ = -A) (H K : EndSpace n) (i j : Idx n) :
    both A H K i j = response A H i j - response A K j i := by
  have e (k : Idx n) : A i k = -A k i := congrFun (congrFun a k) i
  rw [both,response,response,axis_left,axis_right A (K _),sub_eq_add_neg,← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [e];ring

theorem cross_eq (d : Fin n → ℂ) (H K : EndSpace n) (i j : Idx n) :
    both (-jd d) H K i j =
      d (halfIdx i)*response (std n ℂ) K j i - response (jd d) H i j := by
  have p : both (-jd d) H K i j = -both (jd d) H K i j := by
    simp only [both,form,Matrix.neg_apply,mul_neg,neg_mul,Finset.sum_neg_distrib]
    abel
  have t : response (jd d) K j i = d (halfIdx i)*response (std n ℂ) K j i := by
    rw [response,response,axis_right,axis_right,jd,paired_diag,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [Matrix.mul_diagonal];ring
  rw [p,both_eq (jd_skew d),t,neg_sub]

def realize (A : ComplexMat n) (C : Table n) : EndSpace n :=
  (Matrix.of fun k i => C i k.swap / A k k.swap).toLin'

theorem response_realize {A : ComplexMat n} (e : ∀ i j, A i j=0 ↔ j≠i.swap)
    (C : Table n) (i j : Idx n) :
    response A (realize A C) i j = C i j := by
  rw [response,axis_right,Finset.sum_eq_single j.swap]
  · have h : A j.swap j ≠ 0 := fun a => (e _ _).mp a (by simp)
    simp [realize,ax,Matrix.toLin'_apply,Function.swap,h]
  · intro k _ h
    rw [(e _ _).mpr (fun z => h (by rw [z];simp)),mul_zero]
  · simp

end SP03.Series.Flags
end
