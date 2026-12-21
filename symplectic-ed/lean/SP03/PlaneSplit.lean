module
public import SP03.PlanePad

/-! Restriction of the first variation and the transverse kernel test. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge.Plane
open Matrix
variable {m : ℕ} {R S : Type} [CommRing R] [CommRing S]


open Slice.Four
variable {n : ℕ} (f : Fin n ↪ Fin m)

theorem bal_first (A : Frame n R) (B : Frame m R) :
    bal (slot f R*A) B=bal A ((slot f R)ᵀ*B) := by
  simp only [bal,transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (slot f R)ᵀ (J m R),slot_J]

theorem bal_second (A : Frame n R) (B : Frame m R) :
    bal B (slot f R*A)=bal ((slot f R)ᵀ*B) A := by
  simp only [bal,transpose_mul,transpose_transpose,← Matrix.mul_assoc (J m R),
    J_slot,Matrix.mul_assoc]

theorem rest_part (A : Frame n R) (q : Pair R) :
    (slot f R)ᵀ*part (slot f R*A) q=part A q := by
  rw [part_carry _ (J_slot f),← Matrix.mul_assoc,slot_one,Matrix.one_mul]

theorem restricted (d : Idx m → R) (x : State n R) (y : State m R)
    (e : slope (slot f R*fstA x) (diagonal d) (carry (slot f R) x) y=0) :
    slope (fstA x) (diagonal (d ∘ ii f)) x (carry (slot f R)ᵀ y)=0 := by
  simp only [slope,put_zero,diagonal_transpose] at e ⊢
  have a : fstA (carry (slot f R) x)=slot f R*fstA x := rfl
  have b : sndB (carry (slot f R) x)=slot f R*sndB x := rfl
  rw [a,b,bal_first,bal_second,bal_first,bal_second] at e
  have dg : (slot f R)ᵀ*diagonal d=diagonal (d ∘ ii f)*(slot f R)ᵀ := by
    simpa only [transpose_mul,diagonal_transpose] using
      congrArg Matrix.transpose (diag_slot f (d:=d))
  have inv (V : Frame n R) : (slot f R)ᵀ*(slot f R*V)=V := by
    rw [← Matrix.mul_assoc,slot_one,Matrix.one_mul]
  refine ⟨e.1,e.2.1,?_,?_⟩
  · have t := congrArg ((slot f R)ᵀ * ·) e.2.2.1
    simp only [Matrix.mul_sub,Matrix.mul_add,Matrix.mul_zero,transpose_mul,
      ← Matrix.mul_assoc (slot f R)ᵀ (diagonal d),dg,← part_carry _ (slot_J f).symm] at t
    simpa only [Matrix.mul_assoc,inv] using! t
  · have t := congrArg ((slot f R)ᵀ * ·) e.2.2.2
    simp only [Matrix.mul_sub,Matrix.mul_add,Matrix.mul_zero,
      ← Matrix.mul_assoc (slot f R)ᵀ (diagonal d),dg,← part_carry _ (slot_J f).symm] at t
    simpa only [Matrix.mul_assoc,inv] using! t

def Free (q : Pair R) := q 2=0 ∧ IsUnit (q 0*q 1-q 3*q 3)

theorem free_part {q : Pair R} (h : Free q) {A : Frame m R} (c : part A q = 0) : A=0 := by
  have l (i) : A i 0*q 0-(J m R*A) i 1*q 3=0 := by
    have s := congrArg (fun M => M i 0) c
    simpa [part,symm,anti,Matrix.mul_apply,Fin.sum_univ_two,h.1,sub_eq_add_neg] using s
  have r (i) : A i 1*q 1+(J m R*A) i 0*q 3=0 := by
    have s := congrArg (fun M => M i 1) c
    simpa [part,symm,anti,Matrix.mul_apply,Fin.sum_univ_two,h.1] using s
  ext i k
  apply h.2.mul_left_cancel
  rw [Matrix.zero_apply,mul_zero]
  have g := J_apply A
  cases i with
  | inl i =>
    have u := l (.inl i); have v := r (.inr i)
    have w := r (.inl i); have t := l (.inr i)
    simp only [(g _ _).1,(g _ _).2] at u v w t
    fin_cases k
    · change (q 0*q 1-q 3*q 3)*A (.inl i) 0=0
      linear_combination q 1*u+q 3*v
    · change (q 0*q 1-q 3*q 3)*A (.inl i) 1=0
      linear_combination q 0*w-q 3*t
  | inr i =>
    have u := l (.inr i); have v := r (.inl i)
    have w := r (.inr i); have t := l (.inl i)
    simp only [(g _ _).1,(g _ _).2] at u v w t
    fin_cases k
    · change (q 0*q 1-q 3*q 3)*A (.inr i) 0=0
      linear_combination q 1*u-q 3*v
    · change (q 0*q 1-q 3*q 3)*A (.inr i) 1=0
      linear_combination q 0*w+q 3*t


theorem pad_simple {K : Type} [Field K] {d : Idx m → K} {x : State n K}
    (z : ∀ i ∉ Set.range (ii f), d i=0)
    (s : Simple (fstA x) (diagonal (d ∘ ii f)) x)
    (u : Free (left x)) (v : Free (right x)) :
    Simple (slot f K*fstA x) (diagonal d) (carry (slot f K) x) := by
  refine ⟨eq_carry f _ _ _ s.1,?_⟩
  rw [jac_det,← isUnit_iff_ne_zero,← LinearMap.isUnit_iff_isUnit_det,
    LinearMap.isUnit_iff_ker_eq_bot,LinearMap.ker_eq_bot']
  intro y h
  change slope _ _ _ _=0 at h
  have zero : carry (slot f K)ᵀ y=0 := by
    apply regular _ _ _ (isUnit_iff_ne_zero.mpr s.2)
    rw [restricted f d x y h]
    exact (map_zero (derivative (fstA x) (diagonal (d ∘ ii f)) x)).symm
  obtain ⟨l,r,a,b⟩ := put_zero.mp zero
  have nil (A : Frame m K) : part A (0:Pair K)=0 := by
    have w := (part_smul A (0:Pair K) 0).2
    simpa only [zero_smul] using w
  simp only [slope,put_zero,diagonal_transpose,l,r,nil,zero_add] at h
  have p := h.2.2.1
  have q := h.2.2.2
  have o (C : Frame m K) (t : (slot f K)ᵀ*C=0) : diagonal d*C=0 := by
    rw [diag_span f z,Matrix.mul_assoc,t,Matrix.mul_zero]
  rw [o _ b,sub_zero,transpose_mul,Matrix.mul_assoc (fstA x)ᵀ,a,Matrix.mul_zero,
    Matrix.mul_zero,add_zero] at p
  rw [o _ a,sub_zero] at q
  rw [← unpack y]
  exact put_zero.mpr ⟨l,r,free_part u p,free_part v q⟩

end SP03.Series.Gauge.Plane
end

