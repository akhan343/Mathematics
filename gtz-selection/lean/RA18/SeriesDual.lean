module
public import RA18.EqualRigid
@[expose] public section
/-! All invertible choices attain the threshold in the equality case.
The property survives row duplication and weighted complementation. -/
open Matrix Finset
noncomputable section
namespace RA18.Series
open Contact Cuts Equality
variable {ι κ : Type} [Fintype ι] [Fintype κ] {r k : ℕ}
variable {A : Frame ι r} {C : Frame ι k} {S : Finset ι} {w : ι → ℝ}

def Scaled (A B : Frame ι r) := ∃ l : ι → ℝ, (∀ i, l i ≠ 0) ∧ ∀ i, B i = l i • A i

def Exact (A : Frame ι r) :=
  ∀ (B : Frame ι r), Scaled A B → full B →
    ∀ w, (∀ i, 0 < w i) → Feasible B w →
      mass w = 1 ∧ ∀ S : Finset ι, S.card = r → RowBasis B S → Paid B w S

lemma Exact.apply (h : Exact A) (ha : full A) (hw : ∀ i, 0 < w i)
    (hf : Feasible A w) : mass w = 1 ∧ ∀ S : Finset ι, S.card = r → RowBasis A S → Paid A w S :=
  h A ⟨fun _ => 1,fun _ => one_ne_zero,fun _ => (one_smul ℝ _).symm⟩ ha w hw hf

omit [Fintype ι] in
lemma rb_inj (h : RowBasis A S) : Function.Injective (restrict A S).mulVecLin := by
  intro x y he
  by_contra hn
  obtain ⟨i,hi,hne⟩ := h _ (sub_ne_zero.mpr hn)
  apply hne
  rw [dotProduct_sub,sub_eq_zero]
  exact congrFun he ⟨i,hi⟩

omit [Fintype ι] in
lemma rb_card (h : RowBasis A S) : r ≤ S.card := by
  have ht := LinearMap.finrank_le_finrank_of_injective (rb_inj h)
  simpa only [Module.finrank_pi,Fintype.card_fin,Fintype.card_coe] using ht

lemma inverse_rows [DecidableEq ι] (hs : S.card=r) (ha : RowBasis A S)
    (hc : full C) (ho : Aᵀ * C = 0) : RowBasis C Sᶜ := by
  intro z hz
  by_contra! h
  have ht := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := (restrict A S).mulVecLin)
    (by simp [hs])).mp (rb_inj ha)
  obtain ⟨x,hx⟩ := ht (fun i : S => (C *ᵥ z) i)
  have he : (C *ᵥ z) ⬝ᵥ (A *ᵥ x) = 0 := by
    rw [dotProduct_mulVec,← mulVec_transpose,mulVec_mulVec,ho,zero_mulVec,zero_dotProduct]
  have eq : (C *ᵥ z) ⬝ᵥ (C *ᵥ z) = 0 := by
    refine Eq.trans ?_ he
    apply sum_congr rfl;intro i _
    by_cases hi : i ∈ S
    · exact congrArg ((C *ᵥ z) i * ·) (congrFun hx ⟨i,hi⟩).symm
    have h0 : (C *ᵥ z) i = 0 := h i (mem_compl.mpr hi)
    simp [h0]
  exact hz (hc ((dotProduct_self_eq_zero.mp eq).trans C.mulVec_zero.symm))

omit [Fintype ι] in
lemma Scaled.rb {B : Frame ι r} (h : Scaled A B) (ha : RowBasis A S) : RowBasis B S := by
  obtain ⟨l,hl,he⟩ := h
  intro x hx
  obtain ⟨i,hi,hn⟩ := ha _ hx
  refine ⟨i,hi,?_⟩
  rw [he i,smul_dotProduct,smul_eq_mul]
  exact mul_ne_zero (hl i) hn

omit [Fintype ι] in
lemma Scaled.full {B : Frame ι r} (h : Scaled A B) (ha : RA18.full A) : RA18.full B := by
  obtain ⟨l,hl,he⟩ := h
  intro x y eq
  apply ha
  funext i
  have h0 : B i ⬝ᵥ x = B i ⬝ᵥ y := congrFun eq i
  rw [he i,smul_dotProduct,smul_dotProduct,smul_eq_mul,smul_eq_mul] at h0
  exact mul_left_cancel₀ (hl i) h0

omit [Fintype ι] in
lemma Scaled.trans {B G : Frame ι r} (h : Scaled A B) (g : Scaled B G) : Scaled A G := by
  obtain ⟨l,hl,hb⟩ := h
  obtain ⟨m,hm,he⟩ := g
  exact ⟨fun i => m i*l i,fun i => mul_ne_zero (hm i) (hl i),fun i => by rw [he i,hb i,mul_smul]⟩

lemma Exact.dual (h : Exact A) (hn : Fintype.card ι = r+k) (hm : 2 ≤ Fintype.card ι)
    (ha : full A) (ho : Cᵀ * A = 0) : Exact C := by
  classical
  intro B hB hb w hw hf
  obtain ⟨l,hl,he⟩ := hB
  let D : Frame ι r := Matrix.of fun i => (l i)⁻¹ • A i
  have hd : Scaled A D := ⟨fun i => (l i)⁻¹,fun i => inv_ne_zero (hl i),fun _ => rfl⟩
  have hd' := hd.full ha
  have hh : Bᵀ * D = 0 := by
    rw [← ho]
    ext j i
    simp only [Matrix.mul_apply,transpose_apply,D,of_apply,he,Pi.smul_apply,smul_eq_mul]
    exact sum_congr rfl fun q _ => by have := hl q;field_simp
  have hlt := below_one hf.2.1 hw hm
  have hq := feasible_complement (show Fintype.card ι=k+r by omega) hh hb hd' hw hlt hf
  have hg : Scaled D (rescale D w) := by
    refine ⟨fun i => Real.sqrt ((w i*(1-w i))⁻¹),fun i => ?_,fun _ => rfl⟩
    exact (Real.sqrt_pos.2 (inv_pos.mpr (mul_pos (hw i) (sub_pos.mpr (hlt i))))).ne'
  obtain ⟨hs,ht⟩ := h _ (hd.trans hg) (hg.full hd') w hw hq
  refine ⟨hs,fun T hT heT => ?_⟩
  have hcT : Tᶜ.card=r := by rw [card_compl,hT,hn];omega
  have hP := ht _ hcT (hg.rb (inverse_rows hT heT hd' hh))
  simpa using paid_complement hcT hh hd' hw hlt hP


lemma Exact.two (A : Frame ι 2) : Exact A := by
  classical
  intro B _ hb w hw hf
  have hp := spanning hb hw
  obtain ⟨S,hs,hc⟩ := Equality.plane B hf hp
  obtain ⟨hm,_,_,ht⟩ := Cuts.complete_all hf hw hp hs hc
  exact ⟨hm,fun T hT h x => sub_nonneg.mp ((ht T hT h).1 x)⟩

lemma Exact.one (A : Frame ι 1) : Exact A := by
  classical
  intro B _ hb w hw hf
  have hp := spanning hb hw
  let x : Fin 1 → ℝ := fun _ => 1
  have h0 : x ≠ 0 := fun e => one_ne_zero (congrFun e 0)
  have hall (i : ι) := ones B hf hw i
  refine ⟨le_antisymm hf.2.1 ?_,fun S hs _ => ?_⟩
  · by_contra! hn
    have ht : Contact.cost B w x ≤ mass w * Contact.cost B w x := by
      unfold mass;rw [sum_mul]
      apply sum_le_sum
      intro i _
      obtain ⟨v,hv,h⟩ := hf.2.2 ⟨{i},by simp⟩
      change sample B {i} v ≤ Contact.cost B w v at h
      have he (j : ι) : ((B *ᵥ v) j)^2 = (v 0)^2 * ((B *ᵥ x) j)^2 := by
        simp [x,mulVec,dotProduct];ring
      have hn' : v 0 ≠ 0 := fun h => hv (funext fun p => by rw [Subsingleton.elim p 0];exact h)
      rw [sample,sum_singleton,he] at h
      apply mul_le_mul_of_nonneg_left _ (hw i).le
      apply le_of_mul_le_mul_left _ (sq_pos_of_ne_zero hn')
      apply h.trans_eq
      simp only [Contact.cost,he,mul_sum]
      exact sum_congr rfl fun j _ => by ring
    exact ht.not_gt (mul_lt_of_lt_one_left (hp x h0) hn)
  obtain ⟨i,rfl⟩ := card_eq_one.mp hs
  exact hall i

#print axioms Exact.dual
#print axioms Exact.one
#print axioms Exact.two
end RA18.Series
