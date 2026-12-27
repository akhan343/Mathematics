module
public import RA18.SplitSharp
@[expose] public section
/-! Translate the tree calculation into the selected Gram difference. -/
open Matrix Finset
open scoped Classical
noncomputable section
namespace RA18.Cuts
open Contact Complete
variable {r : ℕ}
local notation "V" => (Fin r → ℝ)
variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : Frame ι r} {S : Finset ι} {w : ι → ℝ}
variable {B C : Frame (↥S) r} {b : ↥S → ℝ}
variable {T : Finset ι}

def RowBasis (A : Frame ι r) (T : Finset ι) :=
  ∀ x, x ≠ 0 → ∃ i ∈ T, A i ⬝ᵥ x ≠ 0

def missing (S T : Finset ι) : Finset (↥S) := univ.filter fun i => i.val ∉ T

omit [Fintype ι] in
lemma sizes (hs : S.card = r+1) (ht : T.card = r) :
    (missing S T).card = (T \ S).card+1 := by
  have he : (missing S T).card = (S \ T).card := by
    apply card_bij (fun i _ => i.val)
    · intro i hi
      exact mem_sdiff.mpr ⟨i.property,(mem_filter.mp hi).2⟩
    · exact fun _ _ _ _ he => Subtype.ext he
    intro i hi
    exact ⟨⟨i,(mem_sdiff.mp hi).1⟩,mem_filter.mpr ⟨mem_univ _,(mem_sdiff.mp hi).2⟩,rfl⟩
  have h1 := card_sdiff_add_card_inter S T
  have h2 := card_sdiff_add_card_inter T S
  rw [inter_comm] at h2
  omega

omit [Fintype ι] in
lemma Base.basis_sep (D : Base A S B C b) (h : RowBasis A T) :
    Separates A B (missing S T) (T \ S) := by
  intro i hi j hj hn
  obtain ⟨x,hx⟩ := D.simple.probe i j hn
  have hne : x ≠ 0 := by
    intro e;have h0 := hx.1;simp [e] at h0
  obtain ⟨k,hk,hk'⟩ := h x hne
  have hout : k ∉ S := by
    intro hS
    apply hk'
    apply D.vanish ⟨k,hS⟩
    apply hx.2.2
    · intro e
      exact (mem_filter.mp hi).2 ((congrArg Subtype.val e) ▸ hk)
    intro e
    exact (mem_filter.mp hj).2 ((congrArg Subtype.val e) ▸ hk)
  exact ⟨k,mem_sdiff.mpr ⟨hk,hout⟩,sub_ne_zero.mp ((hx.diff D.simple hn (A k)) ▸ hk')⟩

lemma Base.diff (D : Base A S B C b) (he : IdentityGap A w S) (T : Finset ι) (x : V) :
    sample A T x - Contact.cost A w x = slack A C (missing S T) (T \ S) x := by
  have hh : sample C (missing S T) x = sample A (S \ T) x := by
    apply sum_bij (fun i _ => i.val)
    · intro i hi
      exact mem_sdiff.mpr ⟨i.property,(mem_filter.mp hi).2⟩
    · exact fun _ _ _ _ he => Subtype.ext he
    · intro i hi
      exact ⟨⟨i,(mem_sdiff.mp hi).1⟩,mem_filter.mpr ⟨mem_univ _,(mem_sdiff.mp hi).2⟩,rfl⟩
    exact fun i _ => D.energy i x
  rw [slack,hh,← he x]
  have eq (P Q : Finset ι) : sample A (P \ Q) x + sample A (P ∩ Q) x = sample A P x := by
    unfold sample
    have hd : Disjoint (P \ Q) (P ∩ Q) :=
      disjoint_left.mpr fun _ hp hq => (mem_sdiff.mp hp).2 (mem_inter.mp hq).2
    rw [← sum_union hd]
    congr 1
    ext a
    simp
  have h1 := eq T S
  rw [inter_comm] at h1
  linarith only [h1,eq S T]

lemma Base.selected (D : Base A S B C b) (he : IdentityGap A w S) (H : Compatible A B)
    (ht : T.card = r) (h : RowBasis A T) :
    Sharp (fun x => sample A T x - Contact.cost A w x) := by
  simp_rw [D.diff he]
  exact D.sharp H (D.basis_sep h) (sizes (by simpa using D.simple.size) ht)

lemma Base.raw {R : Matrix (Fin r) (Fin r) ℝ} (hR : IsUnit R.det)
    (D : Base (A * R⁻¹) S B C b) (he : IdentityGap (A * R⁻¹) w S)
    (H : Compatible (A * R⁻¹) B) (ht : T.card = r) (h : RowBasis A T) :
    Sharp (fun x => sample A T x - Contact.cost A w x) := by
  have hb : RowBasis (A * R⁻¹) T := by
    intro x hx
    have hn : R⁻¹ *ᵥ x ≠ 0 := by
      intro e
      apply hx
      calc
        _ = R *ᵥ (R⁻¹ *ᵥ x) := by rw [mulVec_mulVec,mul_nonsing_inv _ hR,one_mulVec]
        _ = 0 := by rw [e,mulVec_zero]
    obtain ⟨i,hi,hv⟩ := h _ hn
    refine ⟨i,hi,?_⟩
    change ((A * R⁻¹) *ᵥ x) i ≠ 0
    rw [← mulVec_mulVec]
    exact hv
  apply (D.selected he H ht hb).transport R.mulVecLin (mulVec_injective_of_det_ne_zero hR.ne_zero)
  intro x
  simp only [sample,Contact.cost,mulVecLin_apply,← mulVec_mulVec]
  rw [show R⁻¹ *ᵥ (R *ᵥ x) = x by rw [mulVec_mulVec,nonsing_inv_mul _ hR,one_mulVec]]

end RA18.Cuts
