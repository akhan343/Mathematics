module
public import FR09.CrossData

/-!
# Paley intersection numbers in odd characteristic

The signs of the quadratic character have zero row sums and known row Gram
matrix. Interpolate a test function bilinearly away from the diagonal and
then correct the diagonal values. The same argument applies to both possible
orientations of the nonzero relations under negation.
-/
@[expose] public section
noncomputable section
namespace FR09.Cross

open Paley

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

def tag (x : F) : Fin 3 := if x = 0 then 0 else if χ x = 1 then 1 else 2

theorem tag_zero (x : F) : tag x = 0 ↔ x = 0 := by
  unfold tag
  split_ifs <;> simp_all

theorem tag_neg (x : F) : tag (-x) = rev (Fintype.card F) (tag x) := by
  by_cases hx : x = 0
  · simp [hx,tag,rev]
  have χneg : χ (-x) = χ (-1 : F) * χ x := by
    rw [← χ_mul, neg_one_mul]
  by_cases hc : Fintype.card F % 4 = 3
  · have hm : χ (-1 : F) = -1 := by
      unfold χ
      rw [quadraticChar_neg_one_iff_not_isSquare.mpr
        (mt FiniteField.isSquare_neg_one_iff.mp (not_not.mpr hc))]
      simp
    rcases signs hx with h|h <;> norm_num [tag,hx,χneg,hm,h,rev,hc] <;> decide
  · have hm : χ (-1 : F) = 1 := by
      unfold χ
      rw [(quadraticChar_one_iff_isSquare (neg_ne_zero.mpr (one_ne_zero' F))).mpr
        (FiniteField.isSquare_neg_one_iff.mpr hc)]
      simp
    simp [tag,hx,χneg,hm,rev,hc]

private def val (i : Fin 3) : ℂ :=
  if i = 0 then 0 else if i = 1 then 1 else -1

private lemma val_tag (x : F) : val (tag x) = χ x := by
  by_cases hx : x = 0
  · simp [hx,tag,val]
  rcases signs hx with h|h <;> norm_num [tag,val,hx,h]

private lemma val_product (hF : ringChar F ≠ 2) (x y : F) :
    (∑ z, val (tag (x-z)) * val (tag (y-z))) =
      (Fintype.card F : ℂ) * (if tag (x-y) = 0 then 1 else 0) - 1 := by
  obtain ⟨w,hw,_,_⟩ := phase_exists (neg_ne_zero.mpr (one_ne_zero' F))
  have he (z : F) : val (tag (x-z)) * val (tag (y-z)) =
      w * χ (x-z) * (w * χ (z-y)) := by
    rw [val_tag,val_tag,mul_mul_mul_comm,hw,show y-z = (-1)*(z-y) by ring,χ_mul]
    ring
  simp only [he,core_sum hF hw,tag_zero,sub_eq_zero]
  split <;> simp

-- The four values on the nonzero relations determine the polynomial.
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

private lemma poly_sum (hF : ringChar F ≠ 2) (x y : F) (f : Fin 3 → Fin 3 → ℂ) :
    (∑ z, poly f (tag (x-z)) (tag (y-z))) =
      (Fintype.card F : ℂ) * const f +
        cross f * ((Fintype.card F : ℂ) * (if tag (x-y) = 0 then 1 else 0) - 1) := by
  have hv (a : F) : ∑ z, val (tag (a-z)) = 0 := by
    simp only [val_tag, χ_row hF]
  simp only [poly,Finset.sum_add_distrib,← Finset.mul_sum,val_product hF,hv,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_zero,add_zero]

set_option maxHeartbeats 800000 in
private lemma table (p : ℕ) (hp : 1 < p) (ho : Odd p) (t : Fin 3) (f : Fin 3 → Fin 3 → ℂ) :
    (p : ℂ) * const f +
      cross f * ((p : ℂ) * (if t = 0 then 1 else 0) - 1) +
      (f 0 (rev p t) - poly f 0 (rev p t)) +
      (if t = 0 then 0 else f t 0 - poly f t 0) =
      ∑ i, ∑ j, (count p t i j : ℂ) * f i j := by
  rw [Nat.odd_iff] at ho
  by_cases h : p % 4 = 3
  · have h2 : p/2 = 2*(p/4)+1 := by omega
    have hn : (p : ℂ) = 4*((p/4 : ℕ) : ℂ)+3 := by exact_mod_cast (by omega : p = 4*(p/4)+3)
    have hr1 : -(1 : Fin 3) = 2 := by decide
    have hr2 : -(2 : Fin 3) = 1 := by decide
    fin_cases t <;>
      norm_num [Fin.sum_univ_three,count,rev,h,h2,hn,hr1,hr2,poly,const,left,right,cross,val] <;>
      ring
  · have h2 : p/2 = 2*(p/4) := by omega
    have hn : (p : ℂ) = 4*((p/4 : ℕ) : ℂ)+1 := by exact_mod_cast (by omega : p = 4*(p/4)+1)
    have hs : ((p/4-1 : ℕ) : ℂ) = ((p/4 : ℕ) : ℂ)-1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ p/4),Nat.cast_one]
    fin_cases t <;>
      norm_num [Fin.sum_univ_three,count,rev,h,h2,hn,hs,poly,const,left,right,cross,val] <;>
      ring

/-- Test-function form of the intersection table for either type of Paley scheme. -/
theorem intersection (ho : Odd (Fintype.card F)) (x y : F) (f : Fin 3 → Fin 3 → ℂ) :
    (∑ z, f (tag (x-z)) (tag (y-z))) =
      ∑ i, ∑ j, (count (Fintype.card F) (tag (x-y)) i j : ℂ) * f i j := by
  have hF := odd_char ho
  conv_lhs =>
    arg 2
    ext z
    rw [interpolate f]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,poly_sum hF]
  have u (i j : F) (b c : ℂ) :
      (if tag (i-j) = 0 then b else c) = (if i = j then b else c) := by
    simp [tag_zero,sub_eq_zero]
  have e : tag (0 : F) = 0 := (tag_zero _).mpr rfl
  have he : tag (y-x) = rev (Fintype.card F) (tag (x-y)) := by
    rw [← neg_sub x y,tag_neg]
  simp only [u, Finset.sum_ite_eq,Finset.mem_univ,ite_true,sub_self,e,he]
  simpa only [u] using table _ Fintype.one_lt_card ho (tag (x-y)) f

#print axioms intersection

end FR09.Cross

