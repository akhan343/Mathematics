module
public import RA18.SwitchBound
@[expose] public section
/-! An infinitesimal perturbation satisfying linear constraints gives an
actual two-sided perturbation. At the extremum no nontrivial one exists. -/
open Matrix Finset Filter Topology
open scoped Classical
noncomputable section
namespace RA18.Contact
variable {n r : ℕ} {A : Frame (Fin n) r} {w : Fin n → ℝ}

namespace Switch
variable {T : Finset (Fin n)} {x : Fin r → ℝ} {p : Hit A w → Fin r → ℝ}

def Active (T U : Finset (Fin n)) (b : Fin n → ℝ) := ∃ i ∈ U \ T, b i ≠ 0

structure Setup (A : Frame (Fin n) r) (w : Fin n → ℝ) (T : Finset (Fin n))
    (x : Fin r → ℝ) (p : Hit A w → Fin r → ℝ) : Prop where
  opt : Extremal A w
  anchor : x ≠ 0
  valid : Valid w
  ref : balance T (chart T w A *ᵥ x) ≤ 0
  tests : Nulls A w p
  common : ∀ S, ¬Active T S.val.val (chart T w A *ᵥ x) → p S = x

lemma cut_setup (ha : Extremal A w) (T : Finset (Fin n))
    (x : Fin r → ℝ) (hx : x ≠ 0) (hc : sample A T x ≤ cost A w x) :
    ∃ p, Setup A w T x p := by
  have hw : Valid w := fun i => ⟨ha.pos i,ha.lt i⟩
  have hb : balance T (chart T w A *ᵥ x) ≤ 0 := by
    rw [← score_self _ w,score_chart hw]
    exact sub_nonpos.mpr hc
  obtain ⟨z,hz⟩ := ha.ok.nulls
  refine ⟨fun U => if Active T U.val.val (chart T w A *ᵥ x)
    then z U else x,ha,hx,hw,hb,?_,fun U hu => by simp [hu]⟩
  intro U
  simp only
  split
  · exact hz U
  next hn =>
    unfold Active at hn
    push Not at hn
    have hu : 0 ≤ score T U.val.val w (chart T w A *ᵥ x) := by
      rw [score_chart hw]
      exact sub_nonneg.mpr (U.property x)
    have he := inactive hw _ hb hu hn w
    rw [score_chart hw] at he
    exact ⟨hx,sub_eq_zero.mp he⟩

lemma setup (ha : Extremal A w) (S : Choice (Fin n) r) :
    ∃ x p, Setup A w S.val x p := by
  obtain ⟨x,hx,hc⟩ := ha.ok.2.2 S
  exact ⟨x,cut_setup ha S.val x hx hc⟩

structure Motion (T : Finset (Fin n)) (x : Fin r → ℝ) (p : Hit A w → Fin r → ℝ)
    (V : Frame (Fin n) r) (d : Fin n → ℝ) (l : Hit A w → ℝ) : Prop where
  fixed : ∀ i ∈ T, ∀ j, V i j = 0
  stay : V *ᵥ x = 0
  orth : ∀ j, ∑ i, (chart T w A *ᵥ x) i * V i j = 0
  linear : ∀ S, ∀ i ∈ S.val.val \ T,
    (V *ᵥ p S) i - l S * (chart T w A *ᵥ x) i =
      d i * ((chart T w A *ᵥ p S) i / w i)
  slopes : ∀ S, (if Active T S.val.val (chart T w A *ᵥ x)
    then slope T S.val.val w (chart T w A *ᵥ p S) (chart T w A *ᵥ x)
           (V *ᵥ p S) d (l S) else l S) = 0

variable {V : Frame (Fin n) r} {d : Fin n → ℝ} {l : Hit A w → ℝ}

lemma Motion.bound (h : Setup A w T x p) (q : Motion T x p V d l)
    (S : Hit A w) {t : ℝ} (ht : Valid (step w d t)) :
    score T S.val.val (step w d t)
      ((chart T w A + t • V) *ᵥ (p S - (t*l S) • x)) ≤
      -(t^2 * magnitude (V *ᵥ p S)) := by
  have hs := q.slopes S
  split at hs
  · have he (i) (hi : i ∈ T) : (V *ᵥ p S) i = 0 := by
      simp [mulVec,dotProduct,q.fixed i hi]
    have ho : ∑ i, (chart T w A *ᵥ x) i * (V *ᵥ p S) i = 0 := by
      change ∑ i, (chart T w A *ᵥ x) i * (∑ j, V i j * p S j) = 0
      simp only [mul_sum,← mul_assoc]
      rw [sum_comm]
      simp only [← sum_mul,q.orth,zero_mul,sum_const_zero]
    have hh := score_bound h.valid ht h.ref he ho (q.linear S)
    rw [score_chart h.valid,(h.tests S).2,sub_self,hs,mul_zero,zero_add,zero_sub] at hh
    rw [moved_vec _ _ _ _ q.stay]
    exact hh
  next hn =>
    have he := h.common S hn
    unfold Active at hn
    push Not at hn
    have hu : 0 ≤ score T S.val.val w (chart T w A *ᵥ x) := by
      rw [score_chart h.valid]; exact sub_nonneg.mpr (S.property x)
    simp only [hs,he,mul_zero,zero_smul,sub_zero,add_mulVec,smul_mulVec,q.stay,smul_zero,
      add_zero,inactive h.valid _ h.ref hu hn,magnitude,Pi.zero_apply,
      ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,sum_const_zero,neg_zero,le_refl]

def path (A : Frame (Fin n) r) (T : Finset (Fin n)) (w : Fin n → ℝ)
    (V : Frame (Fin n) r) (d : Fin n → ℝ) (t : ℝ) :=
  restore T (step w d t) (chart T w A + t • V)

lemma near (hw : Valid w) (A : Frame (Fin n) r) (T : Finset (Fin n))
    (V : Frame (Fin n) r) (d : Fin n → ℝ) :
    Tendsto (path A T w V d) (𝓝 0) (𝓝 A) := by
  have hc : ContinuousAt (path A T w V d) 0 := by
    apply continuousAt_pi.mpr
    intro i
    apply continuousAt_pi.mpr
    intro j
    simp only [path,restore,of_apply]
    apply ContinuousAt.div
    · simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]; fun_prop
    · unfold factor step
      by_cases hi : i ∈ T <;> simp only [hi,↓reduceIte] <;> fun_prop
    simpa [step] using (factor_pos hw T i).ne'
  simpa [ContinuousAt,path,step,restore_chart hw] using hc

lemma valid_near (hw : Valid w) (d : Fin n → ℝ) :
    ∀ᶠ t in 𝓝 (0:ℝ), Valid (step w d t) := by
  unfold Valid
  rw [eventually_all]
  intro i
  have hc : Continuous (fun t : ℝ => step w d t i) := by unfold step; fun_prop
  exact (hc.tendsto 0).eventually (Ioo_mem_nhds (by simpa [step] using (hw i).1)
    (by simpa [step] using (hw i).2))


lemma rigid_path (ha : Extremal A w) (hn0 : 0 < n) (hw0 : Valid w)
    (hp0 : Nulls A w p) (l' : Hit A w → Fin r → ℝ)
    (bound : ∀ S : Hit A w, ∀ {t : ℝ}, Valid (step w d t) →
      score T S.val.val (step w d t)
        ((chart T w A + t • V) *ᵥ (p S - t • l' S)) ≤
        -(t^2 * magnitude (V *ᵥ p S))) : V = 0 ∧ d = 0 := by
  have hd : Tendsto (step w d) (𝓝 0) (𝓝 w) := by
    simpa [step] using (show Continuous (step w d) by unfold step; fun_prop).tendsto 0
  have hc := near hw0 A T V d
  have he : ∀ᶠ t in 𝓝 (0:ℝ), ∀ S, p S - t • l' S ≠ 0 := by
    rw [eventually_all]
    intro S
    have h0 : Continuous (fun t : ℝ => p S - t • l' S) := by fun_prop
    exact (h0.tendsto 0).eventually (isOpen_ne.mem_nhds (by simpa using (hp0 S).1))
  have hm : ∀ᶠ t in 𝓝 (0:ℝ), mass (step w d t) < 1 :=
    ((show Continuous (mass (ι := Fin n)) by unfold mass; fun_prop).continuousAt.tendsto.comp hd).eventually
      (gt_mem_nhds ha.small)
  have hf : ∀ᶠ t in 𝓝 (0:ℝ), full (path A T w V d t) ∧
      Feasible (path A T w V d t) (step w d t) := by
    filter_upwards [rank_near ha.rank hc, nonhits_near hc hd,valid_near hw0 d,he,hm]
      with t ht hN hw h1 h2
    refine ⟨ht,fun i => (hw i).1.le,h2.le,fun U => ?_⟩
    by_cases hU : Covers A w U
    · let S : Hit A w := ⟨U,hU⟩
      refine ⟨_,h1 S,?_⟩
      have hh := bound S hw
      rw [score_restore hw] at hh
      exact sub_nonpos.mp (hh.trans (neg_nonpos.mpr (mul_nonneg (sq_nonneg _)
        (sum_nonneg fun _ _ => sq_nonneg _))))
    obtain ⟨z,hz⟩ := hN U hU
    exact ⟨z,fun h0 => by simp [h0,sample,cost] at hz,hz.le⟩
  have h0 := ha.no_line _ _ hf
  obtain ⟨t,⟨⟨ht,hf'⟩,hn⟩,hp⟩ := (((hf.and (nonhits_near hc hd)).filter_mono
    nhdsWithin_le_nhds).and (show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin)).exists
  have ht0 : step w d t = w := by simp [step,h0]
  rw [ht0] at hf'
  have hn' : ∀ U, Covers (path A T w V d t) w U → Covers A w U := by
    intro U hh
    by_contra hu
    obtain ⟨z,hz⟩ := hn U hu
    rw [ht0] at hz
    exact hz.not_ge (hh z)
  have hpv (S : Hit A w) : V *ᵥ p S = 0 := by
    have hw : Valid (step w d t) := ht0.symm ▸ hw0
    have hh := bound S hw
    rw [score_restore hw] at hh
    change sample (path A T w V d t) S.val.val _ - cost (path A T w V d t) (step w d t) _ ≤ _ at hh
    rw [ht0] at hh
    have hu := ha.persist _ ht hf' hn' S.val S.property
    have h2 := (sub_nonneg.mpr (hu _)).trans hh
    by_contra hne
    have hval : 0 < magnitude (V *ᵥ p S) := by
      simpa [magnitude,dotProduct,sq] using self_pos hne
    exact (not_lt.mpr h2) (neg_neg_of_pos (mul_pos (sq_pos_of_pos hp) hval))
  have hV : V = 0 := by
    ext j a
    exact congrFun (ha.spanning hn0 p hp0 (V j)
      (fun S => congrFun (hpv S) j)) a
  exact ⟨hV,h0⟩

lemma Motion.rigid (h : Setup A w T x p) (q : Motion T x p V d l) :
    V = 0 ∧ d = 0 ∧ l = 0 := by
  obtain ⟨i,_,_⟩ := active_anchor h.opt.rank h.valid h.anchor h.ref
  obtain ⟨hV,h0⟩ := rigid_path (T := T) (V := V) (d := d)
    h.opt (Nat.zero_lt_of_lt i.isLt) h.valid h.tests (fun S => l S • x)
    (fun S t ht => by simpa only [mul_smul] using q.bound h S ht)
  refine ⟨hV,h0,funext fun S => ?_⟩
  by_cases hh : Active T S.val.val (chart T w A *ᵥ x)
  · obtain ⟨j,hj,hj'⟩ := hh
    have hs := q.linear S j hj
    rw [h0,Pi.zero_apply,zero_mul,hV,zero_mulVec,Pi.zero_apply,zero_sub,neg_eq_zero] at hs
    exact (mul_eq_zero.mp hs).resolve_right hj'
  simpa only [hh,↓reduceIte,Pi.zero_apply] using q.slopes S

end Switch
end RA18.Contact

