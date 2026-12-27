module
public import RA18.QR
public import RA18.Plane
@[expose] public section
/-! Successive covariance compression and a volume estimate for real frames. -/
open Matrix Finset
noncomputable section
namespace RA18.Volume.Recompress
variable {ι : Type} {r : ℕ}

private lemma tangent_aux {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (r : ℕ) :
    (a + r * (a-b)) * b ^ r ≤ a * a ^ r := by
  rcases hb.eq_or_lt with h|h
  · subst b
    cases r with
    | zero => simp
    | succ n => simp [mul_nonneg ha.le (pow_nonneg ha.le _)]
  have h0 : -2 ≤ (a-b)/b := by rw [le_div_iff₀ h]; linarith
  have hc := one_add_mul_le_pow h0 r
  rw [show (1:ℝ) + (a-b)/b = a/b by field_simp; ring,div_pow,le_div_iff₀ (pow_pos h _)] at hc
  have h1 : a-b ≤ a*((a-b)/b) := by
    rw [← mul_div_assoc,le_div_iff₀ h]
    nlinarith [sq_nonneg (a-b)]
  have h2 : a + r * (a-b) ≤ a * (1 + r * ((a-b)/b)) := by
    nlinarith [mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) r)]
  exact (mul_le_mul_of_nonneg_right h2 (pow_nonneg hb _)).trans
    (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hc ha.le)

private lemma tangent {s m t : ℝ} (hm : 0 ≤ m) (ha : 0 < s-m)
    (ht : t ≤ s) (hr : (r:ℝ)*m ≤ s-m) :
    t*(s-t)^r ≤ (m+(1-r*m/(s-m))*(t-m))*(s-m)^r := by
  have h : ((t-m) * ((s-t)^r-(s-m)^r)) ≤ 0 := by
    rcases le_total t m with h|h
    · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h)
        (sub_nonneg.mpr (pow_le_pow_left₀ ha.le (by linarith) _))
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h)
      (sub_nonpos.mpr (pow_le_pow_left₀ (by linarith) (by linarith) _))
  have h1 := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hr) h
  have h2 := mul_le_mul_of_nonneg_left (tangent_aux ha (sub_nonneg.mpr ht) r) hm
  field_simp
  linarith only [h1,h2]

private lemma mean {s : Finset ι} {d : ι → ℝ} {N : ℝ}
    (hd : ∀ i ∈ s, 0 ≤ d i) (hp : 0 < ∑ i ∈ s, d i)
    (hn : (s.card:ℝ) ≤ N) (hN : (r:ℝ)+1 ≤ N) (hn1 : 1 < N) :
    ∑ i ∈ s, d i*((∑ j ∈ s, d j)-d i)^r ≤
      (∑ i ∈ s, d i) * (((∑ i ∈ s, d i)*(1-1/N))^r) := by
  let z := ∑ i ∈ s, d i
  let m := z/N
  have hh : 0 < N := by linarith
  have hm : 0 < m := div_pos hp hh
  have h1 : m*N = z := div_mul_cancel₀ z hh.ne'
  have ha : 0 < z-m := by nlinarith
  have hr : (r:ℝ)*m ≤ z-m := by nlinarith
  let u := 1 - r*m/(z-m)
  have hu : u ≤ 1 := sub_le_self _ (div_nonneg (by positivity) ha.le)
  have hcard : (s.card:ℝ)*m ≤ z := by nlinarith
  have hsum : ∑ i ∈ s, (m+u*(d i-m)) ≤ z := by
    rw [sum_add_distrib,← mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul]
    change _ + u*(z-_) ≤ z
    nlinarith
  have h3 : z*(1-1/N) = z-m := by unfold m;ring
  rw [h3]
  apply le_trans _ (mul_le_mul_of_nonneg_right hsum (pow_nonneg ha.le r))
  rw [sum_mul]
  exact sum_le_sum fun i hi => tangent hm.le ha (single_le_sum hd hi) hr

def cap (r : ℕ) : ℝ := max 2 (((r+1).choose 2 : ℕ) : ℝ)

lemma cap_one (r : ℕ) : 1 < cap r := lt_of_lt_of_le (by norm_num) (le_max_left _ _)

lemma cap_rank (r : ℕ) : r ≤ cap r := by
  cases r with
  | zero => exact le_trans (by norm_num) (cap_one _).le
  | succ k =>
    apply le_trans _ (le_max_right _ _)
    have h : k+1 ≤ (k+1+1).choose 2 := by
      rw [Nat.choose_two_right,Nat.add_sub_cancel]
      have : 2 * (k+1) ≤ (k+1+1) * (k+1) := by nlinarith
      omega
    exact_mod_cast h

def gain (r : ℕ) := (1-1/cap (r+1))^r

lemma gain_pos (r : ℕ) : 0 < gain r :=
  pow_pos (sub_pos.mpr ((div_lt_one (by linarith [cap_one (r+1)] : 0 < cap (r+1))).mpr (cap_one _))) _

def constant : ℕ → ℝ
  | 0 => 1
  | r+1 => ((r:ℝ)+1) * constant r / gain r

lemma constant_pos (r : ℕ) : 0 < constant r := by
  induction r with
  | zero => simp [constant]
  | succ r ih => rw [constant]; exact div_pos (by positivity) (gain_pos r)

variable [Fintype ι]

lemma sparse (A : Frame ι r) (d : ι → ℝ) (hd : ∀ i, 0 ≤ d i)
    (ha : isotropic A d) :
    ∃ (s : Finset ι) (u : ι → ℝ), (s.card:ℝ) ≤ cap r ∧
      (∀ i ∈ s, 0 ≤ u i) ∧ (∑ i ∈ s, u i) ≤ (∑ i, d i) ∧
      ∑ i ∈ s, u i • vecMulVec (A i) (A i) = 1 := by
  let e := Fintype.equivFin (Sym2 (Fin r))
  let f := fun (i : ι) j => Sym2.lift
    ⟨fun a b => (A i a) * (A i b),fun _ _ => mul_comm _ _⟩ (e.symm j)
  obtain ⟨s,u,_,hc,hu,hm,he⟩ := compress f univ d (fun i _ => hd i)
  refine ⟨s,u,?_,hu,hm,?_⟩
  · apply le_trans _ (le_max_right _ _)
    simp [Sym2.card] at hc
    exact_mod_cast hc
  unfold isotropic at ha
  rw [← ha]
  ext j k
  simpa [Matrix.sum_apply,vecMulVec,f] using he (e s(j,k))

omit [Fintype ι] in
private lemma choose_row (A : Frame ι (r+1)) (s : Finset ι) (d : ι → ℝ)
    (hcard : (s.card:ℝ) ≤ cap (r+1)) (hd : ∀ i ∈ s, 0 ≤ d i)
    (ha : ∑ i ∈ s, d i • vecMulVec (A i) (A i) = 1) :
    ∃ i ∈ s, A i ≠ 0 ∧
      ((r:ℝ)+1)*((∑ j ∈ s, d j)-d i)^r ≤
        (A i ⬝ᵥ A i)*(∑ j ∈ s, d j)^(r+1) * gain r := by
  let z := ∑ j ∈ s, d j
  have tr : ∑ i ∈ s, d i * (A i ⬝ᵥ A i) = (r:ℝ)+1 := by
    simpa [Matrix.trace_sum,Matrix.trace_smul,Matrix.trace_vecMulVec] using congrArg Matrix.trace ha
  obtain ⟨i,hi,hp⟩ : ∃ i ∈ s, 0 < d i * (A i ⬝ᵥ A i) := by
    by_contra! h
    linarith [sum_nonpos h, Nat.cast_nonneg (α := ℝ) r]
  have hp' : 0 < d i := lt_of_le_of_ne (hd i hi) fun h => by rw [← h,zero_mul] at hp; exact lt_irrefl _ hp
  have hz : 0 < z := hp'.trans_le (single_le_sum hd hi)
  have hn : (r:ℝ)+1 ≤ cap (r+1) := by simpa using cap_rank (r+1)
  have hm := mean hd hz hcard hn (cap_one _)
  by_contra! h
  let u := fun j => d j * (A j ⬝ᵥ A j)*(z^(r+1) * gain r)
  let v := fun j => ((r:ℝ)+1)*(d j * (z-d j)^r)
  have hl : ∑ j ∈ s, u j < ∑ j ∈ s, v j := by
    apply sum_lt_sum
    · intro j hj
      by_cases hj0 : A j = 0
      · have h0 : 0 ≤ z-d j := sub_nonneg.mpr (single_le_sum hd hj)
        simp only [u,v,hj0,dotProduct_zero,mul_zero,zero_mul]
        exact mul_nonneg (by positivity) (mul_nonneg (hd j hj) (pow_nonneg h0 _))
      have hh := mul_le_mul_of_nonneg_left (h j hj hj0).le (hd j hj)
      unfold u v z
      linarith only [hh]
    · have hn0 : A i ≠ 0 := by intro h0; simp [h0] at hp
      refine ⟨i,hi,?_⟩
      have hh := mul_lt_mul_of_pos_left (h i hi hn0) hp'
      unfold u v z
      linarith only [hh]
  unfold u v z at hl
  rw [← sum_mul,tr,← mul_sum] at hl
  apply (not_le_of_gt hl)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold gain
  rw [pow_succ,mul_right_comm,← mul_pow,mul_comm]
  exact hm


variable [DecidableEq ι]

theorem volume (A : Frame ι r) (d : ι → ℝ) (hd : ∀ i, 0 ≤ d i) (ha : isotropic A d) :
    ∃ S : Finset ι, S.card = r ∧ constant r ≤ (rowGram A S).det * (∑ i, d i)^r := by
  induction r generalizing d with
  | zero =>
    exact ⟨∅,by simp,by simp [constant]⟩
  | succ r ih =>
    obtain ⟨s,u,hc,hu,hm,he⟩ := sparse A d hd ha
    obtain ⟨i,hi,hA,hg⟩ := choose_row A s u hc hu he
    let v := fun j => if j ∈ s then u j else 0
    have hv (j) : 0 ≤ v j := by
      unfold v
      split
      · exact hu _ ‹_›
      · exact le_rfl
    have hvA : isotropic A v := by
      unfold isotropic
      simp [v,ite_smul,he]
    obtain ⟨B,hB,hBi,contr⟩ := contraction ι r A v hvA i hA
    let w := fun j => if j ∈ s.erase i then u j else 0
    have hw (j) : 0 ≤ w j := by
      unfold w
      split
      · exact hu _ (mem_erase.mp ‹_›).2
      · exact le_rfl
    have hwB : isotropic B w := by
      unfold isotropic at *
      rw [← hB]
      apply sum_congr rfl
      intro j _
      by_cases hj : j = i
      · simp [hj,hBi]
      · simp [v,w,hj]
    obtain ⟨J,hcJ,hJ⟩ := ih B w hw hwB
    have hpos := lt_of_lt_of_le (constant_pos r) hJ
    have hdet : 0 < (rowGram B J).det :=
      pos_of_mul_pos_left hpos (pow_nonneg (sum_nonneg (fun i _ => hw i)) _)
    have hiJ : i ∉ J := by
      intro hiJ
      have hz : (rowGram B J).det = 0 := by
        apply Matrix.det_eq_zero_of_row_eq_zero (⟨i,hiJ⟩ : J)
        intro j
        simp [rowGram,Matrix.mul_apply,show ∀ k, B i k = 0 from fun k => congrFun hBi k]
      exact hdet.ne' hz
    refine ⟨insert i J,by simp [hiJ,hcJ],?_⟩
    have hw' : ∑ j, w j = (∑ j ∈ s, u j) - u i := by
      rw [← sum_erase_eq_sub hi]
      unfold w
      rw [← sum_filter]
      simp only [filter_mem_eq_inter,univ_inter]
    rw [hw'] at hJ
    rw [contr J hiJ,constant,div_le_iff₀ (gain_pos r)]
    have h1 := mul_le_mul_of_nonneg_left hJ (show 0 ≤ (r:ℝ) + 1 by positivity)
    have h2 := mul_le_mul_of_nonneg_left hg hdet.le
    have h3 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sum_nonneg hu) hm (r+1))
      (mul_nonneg (mul_nonneg (self_nn (A i)) hdet.le) (gain_pos r).le)
    linarith only [h1,h2,h3]

#print axioms volume

private lemma cap_eq {r : ℕ} (hr : 0 < r) :
    cap (r+1) = ((r:ℝ)+1)*(r+2)/2 := by
  have he := Nat.choose_succ_right_eq (r+1+1) 1
  rw [Nat.choose_one_right,Nat.add_sub_cancel] at he
  have h1 : ((r+1+1).choose 2:ℝ)*2 = ((r:ℝ)+2)*(r+1) := by
    norm_cast
  have h2 : (1:ℝ) ≤ r := by exact_mod_cast hr
  unfold cap
  rw [max_eq_right (by nlinarith)]
  nlinarith

theorem formula (r : ℕ) :
    constant r = (r:ℝ)^r * (r+1).factorial * (r+2) / (2 * ((r:ℝ)+2)^r) := by
  induction r with
  | zero => norm_num [constant]
  | succ r ih =>
    rw [constant,div_eq_iff (gain_pos r).ne',ih]
    rw [Nat.factorial_succ (r+1)]
    push_cast
    by_cases hr : r = 0
    · subst r
      norm_num [gain]
    have hr' := Nat.pos_of_ne_zero hr
    have hq : 1-1/cap (r+1) = (r:ℝ)*(r+1+2)/((r+1)*(r+2)) := by
      rw [cap_eq hr']
      field_simp
      ring
    unfold gain
    rw [hq,pow_succ,pow_succ,div_pow,mul_pow,mul_pow]
    field_simp
    ring

theorem three {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : Frame ι 3) (d : ι → ℝ) (hd : ∀ i, 0 ≤ d i)
    (ha : isotropic A d) (h : ∑ i, d i = 3) :
    ∃ S : Finset ι, S.card = 3 ∧ 12/25 ≤ (rowGram A S).det := by
  obtain ⟨S,hS,he⟩ := volume A d hd ha
  rw [formula,h] at he
  norm_num [Nat.factorial] at he
  exact ⟨S,hS,by linarith⟩

/-- Choose an arbitrary first row. The remaining determinant budget depends on
the mass after removing this row. -/
theorem anchored (A : Frame ι (r+1)) (d : ι → ℝ) (hd : ∀ i, 0 ≤ d i)
    (ha : isotropic A d) (i : ι) (hi : A i ≠ 0) :
    ∃ S : Finset ι, S.card = r+1 ∧ i ∈ S ∧
      (A i ⬝ᵥ A i) * constant r ≤ (rowGram A S).det * ((∑ j, d j)-d i)^r := by
  obtain ⟨B,hB,hBi,contr⟩ := contraction ι r A d ha i hi
  let w := fun j => if j = i then 0 else d j
  have hw (j) : 0 ≤ w j := by unfold w; split; exact le_rfl; exact hd j
  have hiso : isotropic B w := by
    unfold isotropic at *
    rw [← hB]
    apply sum_congr rfl
    intro j _
    by_cases hj : j = i
    · simp [hj,hBi]
    · simp [w,hj]
  obtain ⟨S,hS,he⟩ := volume B w hw hiso
  have hp := lt_of_lt_of_le (constant_pos r) he
  have hiS : i ∉ S := by
    intro hiS
    have hz : (rowGram B S).det = 0 := by
      apply Matrix.det_eq_zero_of_row_eq_zero (⟨i,hiS⟩ : S)
      intro j
      simp [rowGram,Matrix.mul_apply,show ∀ k, B i k = 0 from fun k => congrFun hBi k]
    simp [hz] at hp
  refine ⟨insert i S,by simp [hiS,hS],mem_insert_self _ _,?_⟩
  have hw' : ∑ j, w j = (∑ j, d j)-d i := by
    rw [← sum_erase_eq_sub (mem_univ i),← add_sum_erase _ w (mem_univ i)]
    rw [show w i = 0 by simp [w],zero_add]
    exact sum_congr rfl fun j hj => by simp [w,(mem_erase.mp hj).1]
  rw [contr S hiS,mul_assoc,← hw']
  exact mul_le_mul_of_nonneg_left he (self_nn _)

#print axioms anchored
#print axioms formula
#print axioms three
end RA18.Volume.Recompress
