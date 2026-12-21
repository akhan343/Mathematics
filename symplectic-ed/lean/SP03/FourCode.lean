module
public import SP03.FourProjection

/-! A six-bit injection. Only the reference member needs a nonvanishing
amplitude matrix, even when comparing against a putative extra point. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge.Slice.Four
open Matrix
variable {m : ℕ} {R : Type} [CommRing R]

def rt (x : ℂ) := (IsAlgClosed.exists_pow_nat_eq x (n:=2) (by decide)).choose
theorem rt_sq (x : ℂ) : rt x ^ 2=x :=
  (IsAlgClosed.exists_pow_nat_eq x (n:=2) (by decide)).choose_spec
def bit (x : ℂ) : Bool := decide (x=rt (x^2))
theorem signed_rt (x : ℂ) : x=sign (bit x)*rt (x^2) := by
  by_cases k : x=rt (x^2)
  · have h : bit x=true := decide_eq_true k
    rw [h,show sign true=1 from rfl,one_mul]
    exact k
  · have h : bit x=false := decide_eq_false k
    rw [h,show sign false= -1 from rfl,neg_mul,one_mul]
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp (rt_sq (x^2)).symm).resolve_left k

theorem decode {x y : ℂ} (e : x^2=y^2) (h : bit x=bit y) : x=y :=
  (signed_rt x).trans (by rw [h,e,← signed_rt])

def ident (p : V ℂ) : Branch :=
  (bit (p 2+rt (p 0*p 1)*p 3), bit (p 2-rt (p 0*p 1)*p 3))

theorem param_unique {p q : V ℂ} (a : p 0 ≠ 0) (b : p 1 ≠ 0)
    (e : invariant p=invariant q) (l : ident p=ident q) : p=q := by
  have u : q 0=p 0 := congrFun e.symm 0
  have v : q 1=p 1 := congrFun e.symm 1
  have s : p 2*p 3=q 2*q 3 := congrFun e 2
  have t : -((p 0*p 1-p 2^2)*(1-p 3^2)) = -((q 0*q 1-q 2^2)*(1-q 3^2)) := congrFun e 3
  let r := rt (p 0*p 1)
  have k : r^2 = p 0*p 1 := rt_sq _
  have i : r ≠ 0 := fun h => mul_ne_zero a b (by rw [← k,h]; norm_num)
  have g : p 2^2+(r*p 3)^2=q 2^2+(r*q 3)^2 := by
    rw [mul_pow,mul_pow,k]
    rw [u,v] at t
    linear_combination t + (p 2*p 3+q 2*q 3)*s
  unfold ident at l
  rw [u,v] at l
  have x : p 2+r*p 3=q 2+r*q 3 :=
    decode (by linear_combination g + 2*r*s) (Prod.mk.inj l).1
  have y : p 2-r*p 3=q 2-r*q 3 :=
    decode (by linear_combination g - 2*r*s) (Prod.mk.inj l).2
  funext j
  fin_cases j
  · exact u.symm
  · exact v.symm
  · change p 2=q 2
    linear_combination x/2 + y/2
  · change p 3=q 3
    apply mul_left_cancel₀ i
    linear_combination x/2 - y/2

theorem scales {x : Fin 4 → V ℂ} {z : Fin 4 → ℂ} (a : (spanMat x).det ≠ 0)
    (e : ∑ j, row (z j • x j)=∑ j, row (x j)) :
    ∀ i, z i^2=1 := by
  have k : IsUnit (spanMat x)ᵀ.det := by rw [det_transpose,isUnit_iff_ne_zero]; exact a
  have b : (spanMat x)ᵀ *ᵥ (fun j => z j^2) = (spanMat x)ᵀ *ᵥ (fun _ => 1) := by
    funext i
    have l := congrFun e i
    simp only [Finset.sum_apply,row_scale,Pi.smul_apply,smul_eq_mul] at l
    simpa only [mulVec,dotProduct,transpose_apply,spanMat,of_apply,mul_one,one_mul,mul_comm] using l
  exact congrFun (mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr k) b)

variable {n : Fin 4 → Idx m} {d : Idx m → ℂ}
theorem same_frames {p : V ℂ} (o : Oriented n) {v w : Idx m → V ℂ}
    (j : Nice n d p v) (h : Valid d p v) (t : Valid d p w)
    (f : ∀ i, bit (v (n i) 0)=bit (w (n i) 0)) : v=w := by
  let z (i) := w (n i) 0 / v (n i) 0
  have r (i) : w (n i) = z i • v (n i) := by
    obtain ⟨a,b,k,l⟩ := j.2.2.1 i
    exact (t.1 _).unique ((h.1 _).scale _) (isUnit_iff_ne_zero.mpr a)
      (isUnit_iff_ne_zero.mpr b) (isUnit_iff_ne_zero.mpr k) (div_mul_cancel₀ _ l).symm
  have g (i) (a : i ∉ Set.range n) : w i=0 :=
    (t.1 _).zero (isUnit_iff_ne_zero.mpr (j.2.2.2 i a))
  have b : ∀ i, z i^2=1 := by
    apply scales (x:=v ∘ n) j.2.1
    have l := t.2.trans h.2.symm
    rw [forms_on o.inj g,forms_on o.inj (inactive j h)] at l
    simp_rw [r] at l
    exact l
  funext i
  by_cases a : i ∈ Set.range n
  · obtain ⟨k,rfl⟩ := a
    obtain ⟨a,b',c,_⟩ := j.2.2.1 k
    apply (h.1 _).unique (t.1 _) (isUnit_iff_ne_zero.mpr a)
      (isUnit_iff_ne_zero.mpr b') (isUnit_iff_ne_zero.mpr c)
    apply decode _ (f k)
    rw [r,Pi.smul_apply,smul_eq_mul,mul_pow,b,one_mul]
  · rw [g _ a,inactive j h _ a]

end SP03.Series.Gauge.Slice.Four
end
