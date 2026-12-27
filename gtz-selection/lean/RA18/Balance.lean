module
public import RA18.Contact
@[expose] public section
/-! Simultaneous selections at a common scale of one specified row. -/
open Matrix Finset
open scoped Classical
noncomputable section
namespace RA18.Balance
open Contact
variable {ι : Type} [Fintype ι] {r : ℕ} (A : Frame ι r) (w : ι → ℝ) (i : ι)

def rest (x : Fin r → ℝ) := ∑ j ∈ univ.erase i, w j * ((A *ᵥ x) j)^2

def scaled (t : ℝ) : Frame ι r := Matrix.of fun j k =>
  (if j = i then Real.sqrt t else 1) * A j k

omit [Fintype ι] in
lemma eval (t : ℝ) (x : Fin r → ℝ) (j : ι) :
    (scaled A i t *ᵥ x) j = (if j = i then Real.sqrt t else 1) * (A *ᵥ x) j := by
  simp [scaled,mulVec,dotProduct,mul_sum,mul_assoc]

omit [Fintype ι] in
lemma rank {t : ℝ} (ht : 0 < t) (ha : full A) : full (scaled A i t) := by
  intro x y he
  apply ha
  ext j
  have hj := congrFun he j
  rw [eval,eval] at hj
  exact mul_left_cancel₀ (by split <;> positivity : (if j = i then Real.sqrt t else 1) ≠ 0) hj

def Without (t : ℝ) := ∃ S : Finset ι, i ∉ S ∧ S.card ≤ r ∧ ∀ x,
    rest A w i x + w i * t * ((A *ᵥ x) i)^2 ≤ sample A S x

def With (t : ℝ) := ∃ T : Finset ι, i ∉ T ∧ T.card < r ∧ ∀ x,
    rest A w i x ≤ sample A T x + (1-w i) * t * ((A *ᵥ x) i)^2

omit [Fintype ι] in
lemma avoid_sum (t : ℝ) (x : Fin r → ℝ) {S : Finset ι} (hi : i ∉ S) :
    sample (scaled A i t) S x = sample A S x := by
  apply sum_congr rfl
  intro j hj
  rw [eval,ite_eq_right (show j ≠ i from fun h => hi (h ▸ hj)),one_mul]

lemma cost_eq {t : ℝ} (ht : 0 ≤ t) (x : Fin r → ℝ) :
    Contact.cost (scaled A i t) w x = rest A w i x + w i * t * ((A *ᵥ x) i)^2 := by
  unfold Contact.cost rest
  rw [← sum_erase_add _ _ (mem_univ i)]
  congr 1
  · apply sum_congr rfl
    intro j hj
    rw [eval, ite_eq_right (mem_erase.mp hj).1,one_mul]
  rw [eval,ite_eq_left rfl,mul_pow,Real.sq_sqrt ht,mul_assoc]

lemma alternatives {t : ℝ} (ht : 0 ≤ t) :
    Weighted (scaled A i t) w ↔ Without A w i t ∨ With A w i t := by
  constructor
  · rintro ⟨S,hs,h⟩
    change ∀ x, Contact.cost (scaled A i t) w x ≤ sample (scaled A i t) S x at h
    by_cases hi : i ∈ S
    · right
      refine ⟨S.erase i,notMem_erase _ _,?_,?_⟩
      · have := card_erase_add_one hi
        omega
      intro x
      specialize h x
      have e : sample (scaled A i t) S x =
          sample A (S.erase i) x + t * ((A *ᵥ x) i)^2 := by
        rw [← avoid_sum A i t x (notMem_erase i S)]
        unfold sample
        rw [← sum_erase_add S _ hi,eval A i t x i,ite_eq_left rfl,mul_pow,Real.sq_sqrt ht]
      rw [cost_eq A w i ht, e] at h
      linarith
    left
    refine ⟨S,hi,hs,fun x => ?_⟩
    simpa only [cost_eq A w i ht,avoid_sum A i t x hi] using h x
  rintro (⟨S,hi,hs,h⟩|⟨S,hi,hs,h⟩)
  · refine ⟨S,hs,fun x => ?_⟩
    change Contact.cost _ _ _ ≤ sample _ S _
    rw [cost_eq A w i ht,avoid_sum A i t x hi]
    exact h x
  refine ⟨insert i S,by rw [card_insert_of_notMem hi]; omega,fun x => ?_⟩
  change Contact.cost _ _ _ ≤ sample _ (insert i S) _
  rw [cost_eq A w i ht, sample, sum_insert hi, eval A i t x i,ite_eq_left rfl,mul_pow,Real.sq_sqrt ht]
  rw [← sample,avoid_sum A i t x hi]
  linarith [h x]

lemma shared (ha : full A) (hr : r < Fintype.card ι)
    (h : ∀ n, r < n → statement n r) (hw : ∀ j, 0 ≤ w j)
    (hs : ∑ j, w j ≤ 1) (hi : 0 < w i) (he : ∃ x, (A *ᵥ x) i ≠ 0) :
    ∃ t : ℝ, 0 ≤ t ∧ Without A w i t ∧ With A w i t := by
  have hu : IsClosed {t | Without A w i t} := by
    simp only [Without, Set.ofPred_exists, Set.ofPred_and, Set.ofPred_forall]
    exact isClosed_iUnion_of_finite fun S =>
      (isClosed_iInter fun _ => isClosed_const).inter (isClosed_const.inter (isClosed_iInter fun x =>
        isClosed_le (by fun_prop) continuous_const))
  have hv : IsClosed {t | With A w i t} := by
    simp only [With, Set.ofPred_exists, Set.ofPred_and, Set.ofPred_forall]
    exact isClosed_iUnion_of_finite fun S =>
      (isClosed_iInter fun _ => isClosed_const).inter (isClosed_const.inter (isClosed_iInter fun x =>
        isClosed_le continuous_const (by fun_prop)))
  have hc : Set.Ici (0:ℝ) ⊆ {t | Without A w i t} ∪ {t | With A w i t} := by
    rw [← closure_Ioi]
    apply closure_minimal _ (hu.union hv)
    exact fun t ht => (alternatives A w i (le_of_lt ht)).mp
      (weighted_of_uniform _ (rank A i ht ha) hr h w hw hs)
  have hz : Without A w i 0 := by
    rcases hc (le_rfl : (0:ℝ) ∈ Set.Ici 0) with h|⟨T,ht,hk,h⟩
    · exact h
    exact ⟨T,ht,hk.le,by simpa using h⟩
  obtain ⟨x,hx⟩ := he
  let C := sample A univ x
  have hC : 0 ≤ C := sum_nonneg fun _ _ => sq_nonneg _
  have hp : 0 < w i * ((A *ᵥ x) i)^2 := mul_pos hi (sq_pos_of_ne_zero hx)
  let z := (C+1) / (w i * ((A *ᵥ x) i)^2)
  have hZ : 0 ≤ z := by unfold z; positivity
  have hl : With A w i z := by
    rcases hc hZ with ⟨S,_,_,hd⟩|hh
    · have h₁ : sample A S x ≤ C :=
        sum_le_sum_of_subset_of_nonneg (subset_univ S) fun _ _ _ => sq_nonneg _
      have h₂ : 0 ≤ rest A w i x := sum_nonneg fun j _ => mul_nonneg (hw j) (sq_nonneg _)
      have h₃ : z * (w i * ((A *ᵥ x) i)^2) = C+1 := div_mul_cancel₀ _ hp.ne'
      linarith [hd x]
    · exact hh
  exact isPreconnected_closed_iff.mp isPreconnected_Ici _ _ hu hv hc
    ⟨0,le_rfl,hz⟩ ⟨z,hZ,hl⟩

def Joined : Prop :=
  ∃ S T : Finset ι, i ∉ S ∧ S.card ≤ r ∧ i ∉ T ∧ T.card < r ∧
  ∀ x y, (A *ᵥ x) i = (A *ᵥ y) i →
    0 ≤ (1-w i)*(sample A S x-rest A w i x) + w i*(sample A T y-rest A w i y)

theorem join (ha : full A) (hr : r < Fintype.card ι)
    (h : ∀ n, r < n → statement n r) (hw : ∀ j, 0 ≤ w j)
    (hs : ∑ j, w j ≤ 1) (hi : 0 < w i) (hi' : w i < 1)
    (he : ∃ x, (A *ᵥ x) i ≠ 0) : Joined A w i := by
  obtain ⟨t,_,⟨S,hS,hs',hS'⟩,⟨T,hT,ht',hT'⟩⟩ := shared A w i ha hr h hw hs hi he
  refine ⟨S,T,hS,hs',hT,ht',fun x y hxy => ?_⟩
  specialize hS' x
  rw [hxy] at hS'
  linarith [mul_le_mul_of_nonneg_left hS' (sub_nonneg.mpr hi'.le),
    mul_le_mul_of_nonneg_left (hT' y) hi.le]

lemma dilate (S : Finset ι) (a : ℝ) (x : Fin r → ℝ) :
    sample A S (a • x) - rest A w i (a • x) =
    a^2 * (sample A S x - rest A w i x) := by
  simp only [sample, rest, mulVec_smul, Pi.smul_apply, smul_eq_mul, mul_pow, mul_sub, mul_sum]
  congr 1
  apply sum_congr rfl
  intros
  ring

theorem weighted (hi : 0 < w i) (hi' : w i < 1) (h : Joined A w i) : Weighted A w := by
  have he : scaled A i 1 = A := by
    ext j k
    simp [scaled]
  rw [← he, alternatives A w i zero_le_one]
  obtain ⟨S,T,hS,hs,hT,ht,h⟩ := h
  by_contra! hn
  obtain ⟨x,hx⟩ := not_forall.mp (fun h' => hn.1 ⟨S,hS,hs,h'⟩)
  obtain ⟨y,hy⟩ := not_forall.mp (fun h' => hn.2 ⟨T,hT,ht,h'⟩)
  rw [not_le] at hx hy
  have hz : 0 < 1 - w i := sub_pos.mpr hi'
  by_cases hx' : (A *ᵥ x) i = 0
  · specialize h x 0 (by simp [hx'])
    simp only [sample,rest,mulVec_zero,Pi.zero_apply,zero_pow (by decide : 2 ≠ 0),
      mul_zero,sum_const_zero,sub_zero,add_zero] at h
    rw [hx'] at hx
    unfold sample rest at hx
    linarith [mul_lt_mul_of_pos_left hx hz]
  by_cases hy' : (A *ᵥ y) i = 0
  · specialize h 0 y (by simp [hy'])
    simp only [sample,rest,mulVec_zero,Pi.zero_apply,zero_pow (by decide : 2 ≠ 0),
      mul_zero,sum_const_zero,sub_zero,zero_add] at h
    rw [hy'] at hy
    unfold sample rest at hy
    linarith [mul_lt_mul_of_pos_left hy hi]
  specialize h ((A *ᵥ y) i • x) ((A *ᵥ x) i • y) (by simp [mulVec_smul,mul_comm])
  rw [dilate,dilate] at h
  linarith [mul_lt_mul_of_pos_left hx (mul_pos hz (sq_pos_of_ne_zero hy')),
    mul_lt_mul_of_pos_left hy (mul_pos hi (sq_pos_of_ne_zero hx'))]

theorem three : Band 3 ↔ ∀ (ι : Type) (_ : Fintype ι), Fintype.card ι = 6 →
    ∀ A : Frame ι 3, full A → ∀ w : ι → ℝ, (∀ i, 0 < w i) → (∀ i, w i < 1) →
    (∑ j, w j) = 1 → ∀ i, (∃ x, (A *ᵥ x) i ≠ 0) → Joined A w i := by
  constructor
  · intro h ι inst hc A ha w hw hl hs i he
    exact join A w i ha (by omega) (fun n hn => h n 3 (by decide) hn (min_le_left _ _))
      (fun j => (hw j).le) hs.le (hw i) (hl i) he
  intro h
  apply rank_three_band.mpr
  rintro ⟨r,k,ι,inst,hc,he,hl,_,_,B,N,u,hu,hl',ht,_,_,hb,_⟩
  have hr : r = 3 := by omega
  subst r
  have hx : (B *ᵥ (1 : Fin 3 → ℝ)) ≠ 0 := by
    intro h'
    exact one_ne_zero (hb.1 (by simpa using h' : B *ᵥ (1 : Fin 3 → ℝ) = B *ᵥ 0))
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  exact hb.2.2.2 (weighted B u i (hu i) (hl' i) (h ι inst hc B hb.1 u hu hl' ht i ⟨1,hi⟩))

end RA18.Balance
