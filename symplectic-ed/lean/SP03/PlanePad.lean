module
public import SP03.PlaneLinear

/-! Extension by zero onto any chosen set of coordinate pairs. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge.Plane
open Matrix
variable {m : ℕ} {R S : Type} [CommRing R] [CommRing S]


open Slice.Four
variable {n : ℕ}

abbrev Rect (m n : ℕ) (R : Type) := Matrix (Idx m) (Idx n) R
def ii (f : Fin n ↪ Fin m) : Idx n → Idx m := Sum.map f f
def slot (f : Fin n ↪ Fin m) (R : Type) [CommRing R] : Rect m n R :=
  of fun i j => if ii f j=i then 1 else 0

variable (f : Fin n ↪ Fin m)
theorem ii_inj : Function.Injective (ii f) := by
  intro i j e
  rcases i with i|i <;> rcases j with j|j <;> simp [ii,f.injective.eq_iff] at e ⊢; all_goals assumption

theorem slot_T {ι : Type} (M : Matrix (Idx m) ι R) (i : Idx n) (j : ι) :
    ((slot f R)ᵀ*M) i j=M (ii f i) j := by
  simp [slot,Matrix.mul_apply]

theorem slot_at {ι : Type} (M : Matrix (Idx n) ι R) (i : Idx n) (j : ι) :
    (slot f R*M) (ii f i) j=M i j := by
  simp [slot,Matrix.mul_apply,(ii_inj f).eq_iff]

theorem slot_off {ι : Type} (M : Matrix (Idx n) ι R) (i : Idx m) (h : i ∉ Set.range (ii f))
    (j : ι) : (slot f R*M) i j=0 := by
  have t (k) : ii f k≠i := fun e => h ⟨k,e⟩
  simp [slot,Matrix.mul_apply,t]

theorem slot_one : (slot f R)ᵀ*slot f R=1 := by
  ext i j
  rw [slot_T]
  simp [slot,(ii_inj f).eq_iff,Matrix.one_apply,eq_comm]
theorem slot_map (g : R →+* S) : (slot f R).map g = slot f S := by
  ext i j
  simp [slot,apply_ite g]

theorem J_slot : J m R*slot f R=slot f R*J n R := by
  ext i j
  rcases i with i|i <;> rcases j with j|j <;>
    simp [Slice.Four.J,Matrix.mul_apply,Matrix.one_apply,Fintype.sum_sum_type] <;>
    simp [slot,ii]
theorem slot_J : (slot f R)ᵀ * J m R=J n R*(slot f R)ᵀ := by
  have sk (k) : (J k R)ᵀ = -J k R := by
    ext i j; cases i <;> cases j <;> simp [Slice.Four.J,Matrix.one_apply,eq_comm]
  simpa only [transpose_mul,sk,Matrix.neg_mul,Matrix.mul_neg,neg_inj] using
    congrArg Matrix.transpose (J_slot (R:=R) f)

theorem diag_slot {d : Idx m → R} :
    diagonal d * slot f R = slot f R*diagonal (d ∘ ii f) := by
  ext i j; rw [diagonal_mul,mul_diagonal]
  by_cases e : ii f j=i
  · subst i; simp [slot]
  · simp [slot,e]
theorem diag_span {d : Idx m → R} (h : ∀ i ∉ Set.range (ii f), d i=0) :
    diagonal d = slot f R*diagonal (d ∘ ii f)*(slot f R)ᵀ := by
  rw [← diag_slot]
  ext i j
  by_cases k : i ∈ Set.range (ii f)
  · obtain ⟨l,rfl⟩ := k
    rw [diag_slot,Matrix.mul_assoc,slot_at,diagonal_mul,transpose_apply]
    simp [slot,diagonal_apply]
  · simp [Matrix.mul_assoc,diagonal_mul,h i k,diagonal_apply]

def carry (P : Rect m n R) (x : State n R) : State m R :=
  put (left x) (right x) (P*fstA x) (P*sndB x)

theorem carry_map (g : R →+* S) (P : Rect m n R) (x : State n R) :
    g ∘ carry P x=carry (P.map g) (g ∘ x) := by
  rw [carry,put_map,Matrix.map_mul,Matrix.map_mul]; rfl
theorem Z_carry (P : Rect m n R) (x : State n R) :
    Z (carry P x)=P*Z x*Pᵀ := by
  change P*fstA x*(P*sndB x)ᵀ=_
  rw [transpose_mul,Z,Matrix.mul_assoc,Matrix.mul_assoc,Matrix.mul_assoc]
theorem part_carry (P : Rect m n R) (j : J m R * P=P*J n R) (A : Frame n R) (p : Pair R) :
    part (P*A) p=P*part A p := by
  simp only [part,← Matrix.mul_assoc,j,Matrix.mul_add]

theorem bal_both (A B : Frame n R) :
    bal (slot f R*A) (slot f R*B)=bal A B := by
  have h (M : Frame n R) : (slot f R*A)ᵀ*(slot f R*M)=Aᵀ*M := by
    rw [transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (slot f R)ᵀ,slot_one,Matrix.one_mul]
  unfold bal
  simp only [← Matrix.mul_assoc (J m R),J_slot,Matrix.mul_assoc (slot f R),h]

theorem eq_carry (E : Frame n R) (d : Idx m → R) (x : State n R)
    (r : eq E (diagonal (d ∘ ii f)) x=0) :
    eq (slot f R*E) (diagonal d) (carry (slot f R) x)=0 := by
  simp only [eq,put_zero,diagonal_transpose] at r ⊢
  have a : fstA (carry (slot f R) x)=slot f R*fstA x := rfl
  have b : sndB (carry (slot f R) x)=slot f R*sndB x := rfl
  rw [a,b,bal_both,bal_both,part_carry _ (J_slot f),part_carry _ (J_slot f),
    ← Matrix.mul_assoc (diagonal d),← Matrix.mul_assoc (diagonal d),diag_slot,transpose_mul,
    Matrix.mul_assoc Eᵀ,← Matrix.mul_assoc (slot f R)ᵀ,slot_one,Matrix.one_mul]
  refine ⟨r.1,r.2.1,?_,?_⟩
  · simpa only [Matrix.mul_sub,Matrix.mul_add,Matrix.mul_assoc,Matrix.mul_zero] using!
      congrArg (slot f R * ·) r.2.2.1
  · simpa only [Matrix.mul_sub,Matrix.mul_assoc,Matrix.mul_zero] using!
      congrArg (slot f R * ·) r.2.2.2

end SP03.Series.Gauge.Plane
end

