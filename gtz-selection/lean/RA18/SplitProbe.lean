module
public import RA18.SplitCut
@[expose] public section
/-! Difference probes for a split and orthogonality of opposite sides. -/
open Matrix Finset
open scoped Classical
noncomputable section
namespace RA18.Cuts
open Contact Complete
variable {r : ℕ}
local notation "V" => (Fin r → ℝ)
variable {ι : Type} [Fintype ι] {B : Frame ι r} {y : Fin r → ℝ}

def Probe (B : Frame ι r) (i j : ι) (x : V) :=
  B i ⬝ᵥ x = 1 ∧ B j ⬝ᵥ x = -1 ∧ ∀ k, k ≠ i → k ≠ j → B k ⬝ᵥ x = 0

lemma Simple.probe (H : Simple B) (i j : ι) (hij : i ≠ j) :
    ∃ x, Probe B i j x := by
  let S := (univ.erase i).erase j
  have hj : j ∈ (univ.erase i) := mem_erase.mpr ⟨hij.symm,mem_univ _⟩
  have hs : Fintype.card ↥S < Fintype.card (Fin r) := by
    unfold S
    rw [Fintype.card_coe,card_erase_of_mem hj,card_erase_of_mem (mem_univ _),
      card_univ,H.size,Fintype.card_fin]
    have ht := card_pos.mpr ⟨j,hj⟩
    rw [card_erase_of_mem (mem_univ _),card_univ,H.size] at ht
    omega
  obtain ⟨x,hx,h0⟩ := kill (B.submatrix (fun k : ↥S => k.val) id) hs
  have h (k : ι) (hk : k ≠ i) (hk' : k ≠ j) : B k ⬝ᵥ x = 0 :=
    congrFun h0 ⟨k,by simp [S,hk,hk']⟩
  have hp : B i ⬝ᵥ x + B j ⬝ᵥ x = 0 := by
    have he := cancel (B:=B) (fun _ => 1) x
    simp only [H.balance,zero_dotProduct,one_mul] at he
    rw [← sum_erase_add _ _ (mem_univ i),← sum_erase_add _ _ hj] at he
    rw [sum_eq_zero (s:=S) (fun k hk => congrFun h0 ⟨k,hk⟩)] at he
    linarith
  have hn : B i ⬝ᵥ x ≠ 0 := by
    intro e
    apply hx
    apply H.rank
    rw [mulVec_zero]
    ext k
    change B k ⬝ᵥ x = 0
    by_cases hi : k = i
    · rwa [hi]
    by_cases hk : k = j
    · rw [hk];linarith
    exact h k hi hk
  refine ⟨(B i ⬝ᵥ x)⁻¹ • x,?_,?_,?_⟩
  · rw [dotProduct_smul,smul_eq_mul,inv_mul_cancel₀ hn]
  · rw [dotProduct_smul,smul_eq_mul,show B j ⬝ᵥ x = -(B i ⬝ᵥ x) by linarith,
      mul_neg,inv_mul_cancel₀ hn]
  intro k hi hk
  simp [dotProduct_smul,h k hi hk]

variable {i j k l : ι} {x u : Fin r → ℝ}

lemma Probe.value (h : Probe B i j x) (hij : i ≠ j) (f : ι → ℝ) :
    (Bᵀ *ᵥ f) ⬝ᵥ x = f i - f j := by
  have hj : j ∈ (univ.erase i) := mem_erase.mpr ⟨hij.symm,mem_univ _⟩
  rw [cancel,← sum_erase_add _ _ (mem_univ i),← sum_erase_add _ _ hj]
  rw [sum_eq_zero (fun a ha => mul_eq_zero_of_right _ (h.2.2 a
    (mem_erase.mp (mem_erase.mp ha).2).1 (mem_erase.mp ha).1)),h.1,h.2.1]
  ring

lemma Probe.diff (H : Simple B) (h : Probe B i j x) (hij : i ≠ j) (y : V) :
    y ⬝ᵥ x = coord B y i - coord B y j :=
  (congrArg (· ⬝ᵥ x) (H.restore y)).symm.trans (h.value hij _)

lemma Simple.perp (H : Simple B) (hy : Inserts B y) (hx : Probe B i j x)
    (hu : Probe B k l u) (hij : i ≠ j) (hkl : k ≠ l)
    (hi : coord B y i = coord B y j) (hk : coord B y k = coord B y l)
    (hne : coord B y i ≠ coord B y k) : x ⬝ᵥ u = 0 := by
  have hyx : y ⬝ᵥ x = 0 := (hx.diff H hij y).trans (sub_eq_zero.mpr hi)
  have hyu : y ⬝ᵥ u = 0 := (hu.diff H hkl y).trans (sub_eq_zero.mpr hk)
  let f (a : ι) := if coord B y a = coord B y i then coord B x a else 0
  let z := Bᵀ *ᵥ f
  have hz : x = z - (z ⬝ᵥ y) • y := by
    apply H.rank
    ext a
    change B a ⬝ᵥ x = B a ⬝ᵥ (Bᵀ *ᵥ f - ((Bᵀ *ᵥ f) ⬝ᵥ y) • y)
    rw [dotProduct_sub,dotProduct_smul,smul_eq_mul,mul_comm,dotProduct_comm (B a) (Bᵀ *ᵥ f),
      ← H.weighted]
    by_cases ha : coord B y a = coord B y i
    · have hh : B a ⬝ᵥ x = ∑ b, coord B x b * off B y a b := by
        rw [H.weighted,H.restore,dotProduct_comm x y,hyx,mul_zero,sub_zero,dotProduct_comm]
      rw [hh]
      refine sum_congr rfl fun b _ => ?_
      by_cases hb : coord B y b = coord B y i
      · simp [f,hb]
      have hn := H.cross hy a b (show coord B y a ≠ coord B y b by rwa [ha,ne_comm])
      simp [off,hn]
    rw [hx.2.2 a (by rintro rfl; contradiction) (by rintro rfl; exact ha hi.symm)]
    symm
    refine sum_eq_zero fun b _ => ?_
    by_cases hb : coord B y b = coord B y i
    · have hn := H.cross hy a b (show coord B y a ≠ coord B y b by rwa [hb])
      simp [off,hn]
    simp [f,hb]
  rw [hz,sub_dotProduct,smul_dotProduct,hyu,smul_zero,sub_zero]
  unfold z
  rw [hu.value hkl]
  simp [f,← hk,hne.symm]

end RA18.Cuts
