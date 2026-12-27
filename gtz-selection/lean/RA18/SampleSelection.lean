module
public import RA18.LewisTransfer
public import RA18.Average
public import RA18.Higher
@[expose] public section
/-! A fourth-moment test for weighted selection at rank and corank three. -/

open Matrix Finset RA18.Volume
noncomputable section
namespace RA18.Fourth
variable {ι : Type} [Fintype ι]

lemma average_whiten [DecidableEq ι] (A : Frame ι 3) (d : ι → ℝ)
    (C : Fourth.Mat) (hw : Cᵀ * R A d * C = 1) (t : ℝ) :
    (avg (A*C) (powersetCard 3 univ) (mass A d) t).re =
      C.det^2 * objective (T A d) (R A d) t := by
  rw [← average_det,Finset.mul_sum,avg,Complex.re_sum]
  apply sum_congr rfl
  intro S _
  have h : realGram (A*C) S - t • (1 : Fourth.Mat) =
      Cᵀ * (realGram A S - t • R A d) * C := by
    rw [realGram_mul,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,hw]
  rw [sample_real,h,det_mul,det_mul,det_transpose,Complex.mul_re]
  simp only [Complex.ofReal_re,Complex.ofReal_im]
  ring

omit [Fintype ι] in
lemma sample_negative {r : ℕ} (A : Frame ι r) (S : Finset ι) {t : ℝ} (ht : t < 0) :
    0 < (sample A S t).re := by
  rw [sample_real,Complex.ofReal_re,sub_eq_add_neg,← neg_smul,add_comm]
  exact ((PosDef.one.smul (neg_pos.mpr ht)).add_posSemidef (Volume.gram_psd A S)).det_pos

theorem selection (A : Frame ι 3) (hf : full A) (d : ι → ℝ) (hd : ∀ i, 0 < d i)
    (t : ℝ) (ht : 0 ≤ t)
    (hp : ∀ x, 0 ≤ x → x ≤ t → 0 < objective (T A d) (R A d) x) :
    ∃ S : Finset ι, S.card = 3 ∧ (realGram A S - t • R A d).PosDef := by
  classical
  obtain ⟨C,hC,hw⟩ := whiten_R A hf d hd
  let B := powersetCard 3 (univ : Finset ι)
  have hn := mass_nn A d (fun i => (hd i).le)
  have h (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ t) :
      0 < (avg (A*C) B (mass A d) x).re := by
    rw [average_whiten A d C hw]
    exact mul_pos (sq_pos_of_ne_zero hC) (hp x hx hx')
  obtain ⟨S,hS,hpos⟩ := support _ _ _ hn t (h t ht le_rfl)
  have hit (x : ℝ) (hx : x ∈ Set.Icc (-1:ℝ) t) : 0 < (avg (A*C) B (mass A d) x).re := by
    rcases lt_or_ge x 0 with hl|hl
    · simp only [avg,Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
        zero_mul,sub_zero]
      exact sum_pos' (fun i _ => mul_nonneg (hn i) (sample_negative _ _ hl).le)
        ⟨S,hS,mul_pos hpos (sample_negative _ _ hl)⟩
    exact h _ hl hx.2
  obtain ⟨S,hS,_,hsel⟩ := Volume.delete _ _ hn (hereditary A d hd) univ _ (by linarith : -1 < t) hit
  exact ⟨S,(mem_powersetCard.mp hS).2,unwhiten A d t C hC hw S hsel⟩

def PositiveTo (c : ℝ) : Prop :=
  ∀ {ι : Type} [Fintype ι] (A : Frame ι 3) (d : ι → ℝ),
    (∀ i, 0 < d i) → ∑ i, d i = 1 → Balanced A d →
    ∀ t : ℝ, 0 ≤ t → t ≤ c → 0 < objective (T A d) (R A d) t

theorem from_moments {c : ℝ} (hc : c < 1) (hp : PositiveTo c) : Higher.Both 3 c := by
  have h2 : Higher.Mass 2 1 := by
    apply Higher.compression
    intro ι _ A hn w hw hs
    exact small A _ (by rw [card_univ]; norm_num [Higher.count,Nat.choose] at hn; omega)
      w (fun i _ => (hw i).le) hs
  have hc2 : Higher.CoMass 2 1 := by
    intro ι _ r A hn w hw hs
    exact small A univ (by rw [card_univ,hn]) w (fun i _ => hw i) hs
  suffices hh : Higher.Mass 3 c from ⟨hh,Higher.dual_step hc2 hc le_rfl hh⟩
  apply Higher.compression
  intro ι _ A _ w hw hs
  cases isEmpty_or_nonempty ι with
  | inl h0 => exact ⟨∅,by simp,fun x => by simp⟩
  | inr h0 =>
    by_cases hf : full A
    · let t := ∑ i, w i
      have ht : 0 < t := sum_pos (fun i _ => hw i) univ_nonempty
      let d := fun i => w i / t
      have hd (i) : 0 < d i := div_pos (hw i) ht
      have hd1 : ∑ i, d i = 1 := by
        unfold d
        rw [← Finset.sum_div]
        exact div_self ht.ne'
      obtain ⟨B,hB,hbal⟩ := lewis A hf d hd
      obtain ⟨S,hS,hpd⟩ := selection _ (full_mul A hf B hB) d hd t ht.le
        (fun x hx hx' => hp _ d hd hd1 hbal x hx (hx'.trans hs))
      have e : (fun i => t * d i) = w := by
        funext i
        dsimp [d]
        field_simp
      exact e ▸ weighted_of_posDef A d t B hB S hS hpd
    unfold full Function.Injective at hf
    push Not at hf
    obtain ⟨x,y,hxy,hn⟩ := hf
    have hz : A *ᵥ (x-y) = 0 := by rw [mulVec_sub,hxy,sub_self]
    obtain ⟨t,ht,hh⟩ := Higher.dependent h2 A _ (sub_ne_zero.mpr hn) hz w
      (fun i => (hw i).le) (hs.trans hc.le)
    exact ⟨t,by omega,hh⟩

#print axioms selection
#print axioms from_moments
end RA18.Fourth
