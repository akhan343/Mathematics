module
public import RA18.CompletePair
public import RA18.Interior
@[expose] public section
/-! A complete family of contacts is impossible below mass one in any rank. -/
open Matrix Finset
open scoped MatrixOrder Matrix.Norms.L2Operator
noncomputable section
namespace RA18.Complete
open Contact

variable {ι : Type} [Fintype ι] [DecidableEq ι] {r : ℕ}
local notation "V" => (Fin r → ℝ)
variable {A : Frame ι r} {w : ι → ℝ} {S : Finset ι}

def GoodDeletions (A : Frame ι r) (w : ι → ℝ) (S : Finset ι) : Prop :=
  ∀ i ∈ S, ∀ x, Contact.cost A w x ≤ sample A (S.erase i) x

def IdentityGap (A : Frame ι r) (w : ι → ℝ) (S : Finset ι) : Prop :=
  ∀ x, sample A S x - Contact.cost A w x = x ⬝ᵥ x

omit [Fintype ι] in
lemma remove (i : ι) (hi : i ∈ S) (x : V) :
    sample A S x = sample A (S.erase i) x + (A i ⬝ᵥ x)^2 :=
  (sum_erase_add _ (fun i => ((A *ᵥ x) i)^2) hi).symm

lemma positive_gap (hp : ∀ x, x ≠ 0 → 0 < Contact.cost A w x)
    (hne : S.Nonempty) (hc : GoodDeletions A w S) (x : V) (hx : x ≠ 0) :
    Contact.cost A w x < sample A S x := by
  by_contra! hn
  have he (i : ι) (hi : i ∈ S) : (A *ᵥ x) i = 0 := by
    have h := hc i hi x
    change A i ⬝ᵥ x = 0
    nlinarith [remove (A:=A) i hi x]
  have hz : sample A S x = 0 := sum_eq_zero fun i hi => by simp [he i hi]
  obtain ⟨i,hi⟩ := hne
  linarith [hc i hi x,hp x hx,remove (A:=A) i hi x,sq_nonneg (A i ⬝ᵥ x)]

lemma unit_rows (hf : Feasible A w) (hs : S.card = r+1)
    (he : IdentityGap A w S) (hc : GoodDeletions A w S)
    (i : ι) (hi : i ∈ S) : A i ⬝ᵥ A i = 1 := by
  obtain ⟨x,hx,h⟩ := hf.2.2 ⟨S.erase i,by rw [card_erase_of_mem hi,hs]; omega⟩
  change sample A (S.erase i) x ≤ Contact.cost A w x at h
  have hup : (A i ⬝ᵥ A i)^2 ≤ A i ⬝ᵥ A i := by
    linarith only [he (A i),hc i hi (A i),remove (A:=A) i hi (A i)]
  have hlo : x ⬝ᵥ x ≤ (A i ⬝ᵥ x)^2 := by
    linarith only [he x,remove (A:=A) i hi x,h]
  have hcs : (A i ⬝ᵥ x)^2 ≤ (A i ⬝ᵥ A i) * (x ⬝ᵥ x) := by
    simpa only [dotProduct,sq] using sum_mul_sq_le_sq_mul_sq univ (A i) x
  have h1 : 1 ≤ A i ⬝ᵥ A i :=
    le_of_mul_le_mul_right (by rw [one_mul]; exact hlo.trans hcs) (self_pos hx)
  nlinarith

lemma large (hf : Feasible A w) (hw : mass w < 1) (hs : S.card = r+1)
    (he : IdentityGap A w S) (hc : GoodDeletions A w S) :
    ∃ k, k ∉ S ∧ 1 < A k ⬝ᵥ A k := by
  have h := sum_congr (rfl : (univ : Finset (Fin r)) = univ)
    (fun j _ => he (Pi.single j 1))
  simp only [sample,Contact.cost,mulVec,dotProduct_single,Pi.single_eq_same,
    mul_one,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul] at h
  rw [sum_comm,sum_comm (s := univ) (t := univ)] at h
  have hu := unit_rows hf hs he hc
  have h' : (∑ i ∈ S, ∑ j, (A i j)^2) = (r:ℝ)+1 := by
    have u (i : ι) (hi : i ∈ S) : ∑ j, (A i j)^2 = 1 := by
      simpa only [dotProduct,sq] using hu i hi
    rw [sum_congr rfl u]; simp [hs]
  rw [h'] at h
  by_contra! H
  have ha : (∑ i, ∑ j, w i * (A i j)^2) ≤ mass w := by
    refine sum_le_sum fun i _ => ?_
    rw [← mul_sum]
    have ha : A i ⬝ᵥ A i ≤ 1 := if hi : i ∈ S then (hu i hi).le else H i hi
    simpa only [dotProduct,sq,mul_one] using mul_le_mul_of_nonneg_left ha (hf.1 i)
  linarith only [ha,h,hw]

lemma normalized_exclusion (hf : Feasible A w) (hw : mass w < 1) (hs : S.card = r+1)
    (hp : ∀ x, x ≠ 0 → 0 < Contact.cost A w x)
    (he : IdentityGap A w S) (hc : GoodDeletions A w S) : False := by
  let B : Frame (↥S) r := A.submatrix (fun i => i.val) id
  have hh : Spreads B := by
    intro x hx
    have hl : (B *ᵥ x) ⬝ᵥ (B *ᵥ x) = sample A S x := by
      unfold sample
      rw [sum_subtype S (p := fun k => k ∈ S) (fun _ => Iff.rfl) (fun i => ((A *ᵥ x) i)^2)]
      simp only [sq]
      rfl
    rw [hl]
    linarith only [he x,hp x hx]
  obtain ⟨k,hk,hy⟩ := large hf hw hs he hc
  obtain ⟨i,j,hij,hex⟩ := exchange (B := B) (by simp [hs])
    (fun i => unit_rows hf hs he hc _ i.property) hh _ hy
  have hi := i.property
  have hj : j.val ∈ S.erase i.val :=
    mem_erase.mpr ⟨fun h => hij (Subtype.ext h.symm),j.property⟩
  let T := (S.erase i.val).erase j.val
  have hkt : k ∉ T := by simp [T,hk]
  have ht : (insert k T).card = r := by
    rw [card_insert_of_notMem hkt]
    unfold T
    rw [card_erase_of_mem hj,card_erase_of_mem hi,hs]
    have h := card_pos.mpr ⟨j.val,hj⟩
    rw [card_erase_of_mem hi,hs] at h
    omega
  obtain ⟨x,hx,htest⟩ := hf.2.2 ⟨insert k T,ht⟩
  have ht' : (A k ⬝ᵥ x)^2 + sample A T x ≤ Contact.cost A w x := by
    change sample A (insert k T) x ≤ _ at htest
    unfold sample at htest
    rw [sum_insert hkt] at htest
    exact htest
  have hl : (A i.val ⬝ᵥ x)^2 + (A j.val ⬝ᵥ x)^2 < x ⬝ᵥ x + (A k ⬝ᵥ x)^2 := hex x hx
  unfold T at ht'
  linarith only [ht',hl,he x,remove (A:=A) _ hi x,remove (A:=A) _ hj x]


lemma change_basis (hf : Feasible A w) (hs : S.card = r+1)
    (hp : ∀ x, x ≠ 0 → 0 < Contact.cost A w x) (hc : GoodDeletions A w S) :
    ∃ R : Matrix (Fin r) (Fin r) ℝ, IsUnit R.det ∧
      IdentityGap (A * R⁻¹) w S ∧ GoodDeletions (A * R⁻¹) w S ∧
      (∀ x, x ≠ 0 → 0 < Contact.cost (A * R⁻¹) w x) ∧ Feasible (A * R⁻¹) w := by
  let M := Volume.realGram A S - target A w
  have hm (x : V) : x ⬝ᵥ (M *ᵥ x) = sample A S x - Contact.cost A w x := by
    unfold M
    rw [sub_mulVec,dotProduct_sub,Volume.gram_sq,target_value]; rfl
  have pd : M.PosDef := by
    rw [posDef_iff_dotProduct_mulVec]
    constructor
    · ext a b
      simp [M,Volume.realGram,target,vecMulVec,Matrix.sum_apply,mul_comm]
    intro x hx
    rw [star_trivial,hm,sub_pos]
    exact positive_gap hp (card_pos.mp (by omega)) hc x hx
  let R := CFC.sqrt M
  have hr : R * R = M := CFC.sqrt_mul_sqrt_self M pd.posSemidef.nonneg
  have hd : IsUnit R.det := by
    have h := pd.det_pos.ne'
    rw [← hr,det_mul] at h
    exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul h)
  have ht : Rᵀ = R := by
    have h : R.PosSemidef := nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
    exact isHermitian_iff_isSymm.mp h.1
  let B := A * R⁻¹
  have en (x : V) : Contact.cost B w x = Contact.cost A w (R⁻¹ *ᵥ x) := by
    simp only [Contact.cost,mulVec_mulVec,B]
  have sub (T : Finset ι) (x : V) : sample B T x = sample A T (R⁻¹ *ᵥ x) := by
    simp only [sample,mulVec_mulVec,B]
  have cancelR (x : V) : R *ᵥ (R⁻¹ *ᵥ x) = x := by
    rw [mulVec_mulVec,mul_nonsing_inv _ hd,one_mulVec]
  have eq : IdentityGap B w S := by
    intro x
    rw [en,sub,← hm,← hr,← mulVec_mulVec,cancelR,dotProduct_mulVec,← mulVec_transpose,ht,cancelR]
  have good : GoodDeletions B w S := by
    intro i hi x; rw [en,sub]; exact hc i hi _
  have pos (x : V) (hx : x ≠ 0) : 0 < Contact.cost B w x := by
    rw [en]; apply hp; intro e; apply hx; rw [← cancelR x,e,mulVec_zero]
  refine ⟨R,hd,eq,good,pos,hf.1,hf.2.1,?_⟩
  intro T
  obtain ⟨x,hx,hT⟩ := hf.2.2 T
  refine ⟨R *ᵥ x,?_,?_⟩
  · exact fun h => hx (mulVec_injective_of_det_ne_zero hd.ne_zero
      (h.trans R.mulVec_zero.symm))
  rw [en,sub,mulVec_mulVec,nonsing_inv_mul _ hd,one_mulVec]
  exact hT

/-- If every deletion from S dominates a positive target, then some r-set
strictly dominates it whenever the target has mass below one. -/
theorem no_complete (hf : Feasible A w) (hw : mass w < 1) (hs : S.card = r+1)
    (hp : ∀ x, x ≠ 0 → 0 < Contact.cost A w x) :
    ¬ GoodDeletions A w S := by
  intro hc
  obtain ⟨R,_,eq,good,pos,hf'⟩ := change_basis hf hs hp hc
  exact normalized_exclusion hf' hw hs pos eq good

end RA18.Complete
