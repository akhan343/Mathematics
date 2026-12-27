module
public import RA18.SplitProbe
@[expose] public section
/-! Creating the obtuse simplex and the two-row tests in normalized
coordinates from the original all-deletions hypothesis. -/
open Matrix Finset
open scoped Classical
noncomputable section
namespace RA18.Cuts
open Contact Complete
variable {r : ℕ}
local notation "V" => (Fin r → ℝ)
variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : Frame ι r} {S : Finset ι} {w : ι → ℝ}
variable {B C : Frame (↥S) r} {b : ↥S → ℝ}
open Stable

structure Base (A : Frame ι r) (S : Finset ι)
    (B C : Frame (↥S) r) (b : ↥S → ℝ) : Prop where
  simple : Simple B
  pos : ∀ i, 0 < b i
  repr : ∀ i, B i = b i • C i
  units : ∀ i, C i ⬝ᵥ C i = 1
  energy : ∀ i x, (C i ⬝ᵥ x)^2 = (A i.val ⬝ᵥ x)^2
  ins : ∀ k, Inserts B (A k)

lemma normalized_units (hf : Feasible A w) (hw : ∀ i, 0 < w i)
    (hs : S.card = r+1) (he : IdentityGap A w S) (hc : GoodDeletions A w S)
    (hh : Spreads (base A S)) :
    mass w = 1 ∧ ∀ i, A i ⬝ᵥ A i = 1 := by
  have ht := Stable.trace hs he
  have hu : total A S = 0 :=
    sum_eq_zero fun i hi => sub_eq_zero.mpr (unit_rows hf hs he hc i hi)
  rw [hu,zero_add] at ht
  have hl (i : ι) : A i ⬝ᵥ A i ≤ 1 := by
    by_cases hi : i ∈ S
    · exact (unit_rows hf hs he hc i hi).le
    by_contra! hn
    obtain ⟨a,b,hne,h⟩ := Complete.exchange (B:=base A S) (by simp [hs])
      (fun a => unit_rows hf hs he hc _ a.property) hh _ hn
    obtain ⟨x,hx,hx'⟩ := (tests hf hs he hi).failure a b hne
    exact (h x hx).not_ge hx'
  have h0 (i : ι) (_ : i ∈ univ) : w i * excess A i ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (hw i).le (sub_nonpos.mpr (hl i))
  have heq := le_antisymm (sum_nonpos h0) (ht.symm ▸ sub_nonneg.mpr hf.2.1)
  refine ⟨by linarith only [heq,ht],fun i => sub_eq_zero.mp ?_⟩
  exact (mul_eq_zero.mp ((sum_eq_zero_iff_of_nonpos h0).mp heq i (mem_univ _))).resolve_left (hw i).ne'

lemma insert_all (hf : Feasible A w) (hu : ∀ i, A i ⬝ᵥ A i = 1)
    (hs : S.card = r+1) (he : IdentityGap A w S) (H : Simple B)
    {z : ↥S → ℝ} (hB : ∀ i, B i = z i • A i.val)
    (k : ι) : Inserts B (A k) := by
  refine ⟨hu k,fun i j hij => ?_⟩
  have hi := H.obt i j hij
  by_cases hk : k ∈ S
  · by_cases h1 : i.val = k
    · simp [off,hB i,h1,smul_dotProduct,hu,dotProduct_comm (B j) (A k)]
    by_cases h2 : j.val = k
    · simp [off,hB j,h2,dotProduct_smul,smul_dotProduct,hu,mul_comm]
    have ha := H.obt i ⟨k,hk⟩ (fun eq => h1 (congrArg Subtype.val eq))
    have hb := H.obt j ⟨k,hk⟩ (fun eq => h2 (congrArg Subtype.val eq))
    simp only [hB ⟨k,hk⟩,dotProduct_smul,smul_eq_mul] at ha hb
    have hl : 0 < (B i ⬝ᵥ A k)*(B j ⬝ᵥ A k) := by
      apply pos_of_mul_pos_left _ (sq_nonneg (z ⟨k,hk⟩))
      linarith only [mul_pos_of_neg_of_neg ha hb]
    exact sub_nonpos.mpr (hi.trans hl).le
  have h := exchange_bound (e:=0) (by norm_num) (by norm_num)
    (a:=A i.val) (b:=A j.val) (y:=A k)
    (by rw [hu]; norm_num) (by rw [hu]; norm_num)
    ((tests hf hs he hk).failure i j hij)
  rw [hu] at h
  apply le_of_mul_le_mul_left _ (neg_pos.mpr hi)
  simp only [off,hB i,hB j,smul_dotProduct,dotProduct_smul,smul_eq_mul]
  linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg (z i*z j))]

theorem normalized_base (hf : Feasible A w) (hw : ∀ i, 0 < w i)
    (hp : ∀ x, x ≠ 0 → 0 < Contact.cost A w x)
    (hs : S.card = r+1) (he : IdentityGap A w S) (hc : GoodDeletions A w S) :
    mass w = 1 ∧ ∃ B C b, Base A S B C b := by
  let M := base A S
  have hh : Spreads M := by
    intro x hx
    have hl : (M *ᵥ x) ⬝ᵥ (M *ᵥ x) = sample A S x := by
      unfold sample
      rw [sum_subtype S (p := fun k => k ∈ S) (fun _ => Iff.rfl) (fun i => ((A *ᵥ x) i)^2)]
      simp only [sq]
      rfl
    rw [hl]
    linarith only [he x,hp x hx]
  obtain ⟨hm,hu⟩ := normalized_units hf hw hs he hc hh
  have ht : Fintype.card ↥S = r+1 := by simp [hs]
  obtain ⟨z,hz,h0⟩ := kill Mᵀ (by simp [ht])
  obtain ⟨k,hk⟩ : ∃ k, z k ≠ 0 := by
    by_contra! h; exact hz (funext h)
  have hm' : ∀ i, M i ⬝ᵥ M i = 1 := fun i => hu i.val
  have hn (i : ↥S) : z i ≠ 0 := by
    by_cases hki : k=i
    · rwa [← hki]
    exact right_ne_zero_of_mul (left_ne_zero_of_mul (obtuse ht hm' hh h0 k i hki hk).ne)
  let B : Frame (↥S) r := Matrix.of fun i j => z i * M i j
  have eq (i) : B i = z i • M i := rfl
  have H : Simple B := by
    refine ⟨ht,?_,?_,?_⟩
    · ext j
      simpa [B,mulVec,dotProduct,mul_comm] using congrFun h0 j
    · intro i j hij
      rw [eq,eq,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul]
      linarith only [obtuse ht hm' hh h0 i j hij (hn i)]
    intro x y hxy
    have ht' : M *ᵥ (x-y) = 0 := by
      ext i
      rw [mulVec_sub,Pi.sub_apply,Pi.zero_apply,sub_eq_zero]
      have h1 : B i ⬝ᵥ x = B i ⬝ᵥ y := congrFun hxy i
      rw [eq,smul_dotProduct,smul_dotProduct,smul_eq_mul,smul_eq_mul] at h1
      exact mul_left_cancel₀ (hn i) h1
    by_contra h
    have hl := hh _ (sub_ne_zero.mpr h)
    rw [ht',dotProduct_zero] at hl
    exact hl.not_ge (self_nn _)
  let C : Frame (↥S) r := Matrix.of fun i j => z i / |z i| * M i j
  have eq' (i) : C i = (z i / |z i|) • M i := rfl
  refine ⟨hm,B,C,fun i => |z i|,H,fun i => abs_pos.mpr (hn i),?_,?_,?_,
    insert_all hf hu hs he H (z:=z) eq⟩
  · intro i
    rw [eq,eq',smul_smul,mul_div_cancel₀ _ (abs_ne_zero.mpr (hn i))]
  · intro i
    rw [eq',smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,hm',
      mul_one,← sq,div_pow,sq_abs,div_self (pow_ne_zero _ (hn i))]
  intro i x
  rw [eq',smul_dotProduct,smul_eq_mul,mul_pow,div_pow,sq_abs,div_self (pow_ne_zero _ (hn i)),one_mul]
  rfl

end RA18.Cuts
