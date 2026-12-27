module
public import RA18.Interlace
@[expose] public section
/-! A simultaneous quadratic contraction proof of the real-rootedness
ingredient of the strongly Rayleigh interlacing method. -/
open Complex Finset
noncomputable section
namespace RA18.Volume
def Upper (z : ℂ) := 0 < z.im
def Closed (z : ℂ) := 0 ≤ z.im
lemma Upper.ne {z} (h : Upper z) : z ≠ (0:ℂ) := by intro e; simp [e,Upper] at h
lemma Upper.neg_inv {z} (h : Upper z) : Upper (-z⁻¹) := by
  simp only [Upper,neg_im,inv_im,neg_div,neg_neg]
  exact div_pos h (normSq_pos.mpr h.ne)

lemma quadratic (a b c : ℂ) (h : ∀ t : ℂ, Closed t → a*t^2+b*t+c ≠ 0) :
    c-a ≠ 0 := by
  intro e
  rw [sub_eq_zero.mp e] at h
  have ha : a ≠ 0 := by simpa using h 0 (by simp [Closed])
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq ((b/(2*a))^2-1) zero_lt_two
  let t := x - b/(2*a)
  have ht : a*t^2+b*t+a = 0 := by
    unfold t
    field_simp at hx ⊢
    linear_combination hx
  by_cases hg : Closed t
  · exact h t hg ht
  have hi : Closed t⁻¹ := by
    rw [Closed,inv_im]
    exact div_nonneg (neg_nonneg.mpr (le_of_not_ge hg)) (normSq_nonneg _)
  have ht0 : t ≠ 0 := by intro e; simp [Closed,e] at hg
  apply h t⁻¹ hi
  field_simp
  linear_combination ht

lemma product (z : ℂ) (hz : z.im ≠ 0) :
    ∃ w ρ : ℂ, Upper w ∧ Upper ρ ∧ w*ρ = z := by
  obtain ⟨u,hu⟩ := IsAlgClosed.exists_pow_nat_eq z zero_lt_two
  have h : u.im ≠ 0 := by
    intro he
    apply hz
    rw [← hu,sq,mul_im,he]
    ring
  rcases lt_or_gt_of_ne h with h|h
  · exact ⟨-u,-u,by simpa [Upper],by simpa [Upper],by simpa [sq] using hu⟩
  exact ⟨u,u,h,h,by simpa [sq] using hu⟩

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def Stable (B : Finset (Finset ι)) (m : Finset ι → ℝ) : Prop :=
  ∀ y : ι → ℂ, (∀ i, Upper (y i)) → ∑ S ∈ B, (m S:ℂ) * ∏ i ∈ S, y i ≠ 0

def Affine (D : (ι → ℂ) → ℂ) : Prop :=
  ∀ x, (∀ i, Closed (x i)) → ∀ i, ∃ a b : ℂ, ∀ t : ℂ, D (Function.update x i t) = a+t*b

def hit (ρ : ℂ) (S : Finset ι) (i : ι) := if i ∈ S then -ρ⁻¹ else 0

def term (D : (ι → ℂ) → ℂ) (ρ : ℂ) (T S : Finset ι) (x y : ι → ℂ) :=
  (∏ i ∈ S, if i ∈ T then ρ else ρ+y i) *
  D (fun i => if i ∈ T then hit ρ S i else x i)

omit [Fintype ι] in
lemma term_step (D : (ι → ℂ) → ℂ) (hD : Affine D) (ρ : ℂ) (hr : Upper ρ)
    (T S : Finset ι) (i : ι) (hi : i ∉ T) (x y : ι → ℂ) (hx : ∀ j, Closed (x j)) :
    ∃ a b c : ℂ, (∀ t, term D ρ T S (Function.update x i t) (Function.update y i t) =
      a*t^2+b*t+c) ∧ term D ρ (insert i T) S x y = c-a := by
  let z := fun j => if j ∈ T then hit ρ S j else x j
  have hz (j) : Closed (z j) := by
    unfold z hit
    split_ifs
    · exact le_of_lt hr.neg_inv
    · simp [Closed]
    exact hx _
  obtain ⟨p,q,h⟩ := hD z hz i
  have h1 (t) : (fun j => if j ∈ T then hit ρ S j else Function.update x i t j) =
      Function.update z i t := by
    funext j
    by_cases hji : j = i <;> simp [z,hji,hi]
  have h2 : (fun j => if j ∈ insert i T then hit ρ S j else x j) =
      Function.update z i (hit ρ S i) := by
    funext j
    by_cases hji : j = i <;> simp [z,hji,hi]
  let L := ∏ j ∈ S.erase i, if j ∈ T then ρ else ρ+y j
  have he (t) : (∏ j ∈ S.erase i, if j ∈ T then ρ else ρ + Function.update y i t j) = L := by
    apply Finset.prod_congr rfl
    intro j hj
    simp [(Finset.mem_erase.mp hj).1]
  have hf : (∏ j ∈ S.erase i, if j ∈ insert i T then ρ else ρ+y j) = L := by
    apply Finset.prod_congr rfl
    intro j hj
    simp [(Finset.mem_erase.mp hj).1]
  by_cases hiS : i ∈ S
  · refine ⟨L*q,L*(p+ρ*q),L*ρ*p,fun t => ?_,?_⟩
    · unfold term
      rw [h1,h,← Finset.prod_erase_mul _ _ hiS,he,ite_eq_right hi,Function.update_self]
      ring
    unfold term
    rw [h2,h,← Finset.prod_erase_mul _ _ hiS,hf,ite_eq_left (mem_insert_self i T),hit,ite_eq_left hiS]
    have hρ := hr.ne
    field_simp
    ring
  · rw [erase_eq_of_notMem hiS] at he hf
    refine ⟨0,L*q,L*p,fun t => ?_,?_⟩
    · unfold term
      rw [h1,h,he]
      ring
    unfold term
    rw [h2,h,hf,hit,ite_eq_right hiS]
    ring

lemma merge (B : Finset (Finset ι)) (m : Finset ι → ℝ) (hs : Stable B m)
    (D : (ι → ℂ) → ℂ) (hD : Affine D) (hn : ∀ x, (∀ i, Closed (x i)) → D x ≠ 0)
    (ρ : ℂ) (hr : Upper ρ) :
    ∑ S ∈ B, (m S:ℂ) * ρ^S.card * D (hit ρ S) ≠ 0 := by
  have main (T : Finset ι) (x y : ι → ℂ) (hx : ∀ i, Closed (x i)) (hy : ∀ i, Closed (y i)) :
      ∑ S ∈ B, (m S:ℂ) * term D ρ T S x y ≠ 0 := by
    induction T using Finset.induction_on generalizing x y with
    | empty =>
      have hh := hs (fun i => ρ+y i) fun i => by
        rw [Upper,add_im]; exact add_pos_of_pos_of_nonneg hr (hy i)
      simpa [term,← mul_assoc,← Finset.sum_mul] using mul_ne_zero hh (hn x hx)
    | @insert i T hi ih =>
      choose a b c h1 h2 using fun S => term_step D hD ρ hr T S i hi x y hx
      have h0 (z : ι → ℂ) (hz : ∀ i, Closed (z i)) (t) (ht : Closed t) :
          ∀ j, Closed (Function.update z i t j) := by
        intro j
        by_cases hj : j = i <;> simp [hj,hz,ht]
      simp_rw [h2,mul_sub,Finset.sum_sub_distrib]
      apply quadratic _ (∑ S ∈ B, (m S:ℂ) * b S)
      intro t ht
      have hh := ih _ _ (h0 _ hx t ht) (h0 _ hy t ht)
      simp_rw [fun S => h1 S t] at hh
      convert hh using 2
      simp only [Finset.sum_mul,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro S _
      ring
  simpa [term,mul_assoc] using main univ 0 0 (fun _ => by simp [Closed])
    (fun _ => by simp [Closed])

end RA18.Volume
