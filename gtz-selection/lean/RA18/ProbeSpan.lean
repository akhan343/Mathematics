module
public import RA18.Extremal
@[expose] public section
/-! Kernel spanning from perturbing the design at fixed weights. -/
open Matrix Finset Filter Topology
open scoped Classical
noncomputable section
namespace RA18.Contact
variable {n r : ℕ} {A : Frame (Fin n) r} {w : Fin n → ℝ}

theorem Extremal.no_line (ha : Extremal A w) (D : ℝ → Frame (Fin n) r) (v : Fin n → ℝ)
    (hf : ∀ᶠ t in 𝓝 (0:ℝ), full (D t) ∧ Feasible (D t) (step w v t)) :
    v = 0 := by
  have he : ∀ᶠ t in 𝓝 (0:ℝ), mass w ≤ mass (step w v t) ∧
      (mass (step w v t) = mass w → magnitude (step w v t) ≤ magnitude w) :=
    hf.mono fun t ht => ha.best _ ht.1 _ ht.2
  have he' := (continuous_neg.tendsto (0:ℝ)).eventually (by simpa only [neg_zero] using he :
      ∀ᶠ t in 𝓝 (-(0:ℝ)), mass w ≤ mass (step w v t) ∧
      (mass (step w v t) = mass w → magnitude (step w v t) ≤ magnitude w))
  obtain ⟨t,⟨h1,h2⟩,hp⟩ := (((he.and he').filter_mono nhdsWithin_le_nhds).and
    (show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin)).exists
  rw [step_mass,le_add_iff_nonneg_right] at h1
  rw [step_mass,le_add_iff_nonneg_right] at h2
  have hz : t * mass v = 0 := by linarith [h1.1,h2.1]
  have h3 := h1.2 (by linarith)
  have h4 := h2.2 (by linarith)
  by_contra hne
  have hd : 0 < magnitude v := by simpa [magnitude,dotProduct,sq] using self_pos hne
  have h : magnitude (step w v t) + magnitude (step w v (-t)) =
      2 * magnitude w + 2*t^2*magnitude v := by
    simp only [magnitude,step,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  linarith [show 0 < 2*t^2*magnitude v by positivity]

lemma rank_near (ha : full A) {B : ℝ → Frame (Fin n) r} (hc : Tendsto B (𝓝 0) (𝓝 A)) :
    ∀ᶠ t in 𝓝 (0:ℝ), full (B t) := by
  have h : IsOpen {C : Frame (Fin n) r | full C} := by
    simp only [full_iff]
    exact isOpen_ne_fun (continuous_id.matrix_transpose.matrix_mul continuous_id).matrix_det
      continuous_const
  exact hc (h.mem_nhds ha)

lemma nonhits_near {B : ℝ → Frame (Fin n) r} {v : ℝ → Fin n → ℝ}
    (hc : Tendsto B (𝓝 0) (𝓝 A)) (hv : Tendsto v (𝓝 0) (𝓝 w)) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ U : Choice (Fin n) r, ¬ Covers A w U →
      ∃ x, sample (B t) U.val x < cost (B t) (v t) x := by
  rw [eventually_all]
  intro U
  by_cases h : Covers A w U
  · exact Eventually.of_forall fun _ hn => False.elim (hn h)
  unfold Covers at h
  push Not at h
  obtain ⟨x,hx⟩ := h
  have h1 : Continuous (fun p : Frame (Fin n) r × (Fin n → ℝ) =>
      sample p.1 U.val x - cost p.1 p.2 x) := by
    simp only [sample,cost,mulVec,dotProduct]
    fun_prop
  have h2 := (h1.tendsto (A,w)).comp (hc.prodMk_nhds hv)
  filter_upwards [h2.eventually (gt_mem_nhds (sub_neg.mpr hx))] with t ht
  exact fun _ => ⟨x,sub_neg.mp ht⟩

lemma mixed (U : Choice (Fin n) r) (h : Covers A w U) (x y : Fin r → ℝ)
    (hx : sample A U.val x = cost A w x) :
    ∑ i ∈ U.val, (A *ᵥ x) i * (A *ᵥ y) i =
      ∑ i, w i * ((A *ᵥ x) i * (A *ᵥ y) i) := by
  have he := congrArg (fun z => y ⬝ᵥ z) (annihilate U h x hx)
  simp only [Volume.realGram,target,sum_mulVec,dotProduct_sum,smul_mulVec,
    vecMulVec_mulVec,dotProduct_smul,smul_eq_mul] at he
  simpa only [mulVec,dotProduct_comm y, show ∀ a b : ℝ, MulOpposite.op a • b = a*b from
    fun a b => mul_comm b a] using he

theorem Extremal.spanning (ha : Extremal A w) (hn : 0 < n)
    (z : Hit A w → Fin r → ℝ) (hz : Nulls A w z)
    (y : Fin r → ℝ) (hy : ∀ S, y ⬝ᵥ z S = 0) : y = 0 := by
  have hh := counting ⟨ha.ok,ha.best A ha.rank⟩ ha.pos ha.small
  rw [Fintype.card_fin] at hh
  obtain ⟨S⟩ := Fintype.card_pos_iff.mp (hn.trans_le hh)
  obtain ⟨i,hi⟩ : ∃ i, (A *ᵥ z S) i ≠ 0 := by
    by_contra! no
    exact (hz S).1 (ha.rank (by rw [mulVec_zero]; exact funext no))
  let B (t : ℝ) := A + t • vecMulVec (Pi.single i (1:ℝ)) y
  have he (t : ℝ) (T : Hit A w) : B t *ᵥ z T = A *ᵥ z T := by
    simp [B,add_mulVec,smul_mulVec,vecMulVec_mulVec,hy]
  have hc : Tendsto B (𝓝 0) (𝓝 A) := by
    simpa [B] using (show Continuous B by unfold B; fun_prop).tendsto 0
  have h := (rank_near ha.rank hc).and (nonhits_near hc (tendsto_const_nhds (x := w)))
  obtain ⟨t,⟨ht,hN⟩,hp⟩ := ((h.filter_mono nhdsWithin_le_nhds).and
    (show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin)).exists
  have hb : Feasible (B t) w := by
    refine ⟨ha.ok.1,ha.ok.2.1,fun U => ?_⟩
    by_cases hh' : Covers A w U
    · let T : Hit A w := ⟨U,hh'⟩
      refine ⟨z T,(hz T).1,?_⟩
      simpa only [sample,cost,he] using (hz T).2.le
    obtain ⟨x,hx⟩ := hN U hh'
    exact ⟨x,fun h0 => by simp [h0,sample,cost] at hx,hx.le⟩
  have hB := ha.persist _ ht hb (fun U hB => by
    by_contra h0
    obtain ⟨x,hx⟩ := hN U h0
    exact hx.not_ge (hB x)) _ S.property
  have ht' := mixed S.val hB (z S) y (by simpa only [sample,cost,he] using (hz S).2)
  have hmix := mixed S.val S.property (z S) y (hz S).2
  have hby : B t *ᵥ y = A *ᵥ y + t • ((y ⬝ᵥ y) • Pi.single i (1:ℝ)) := by
    unfold B
    rw [add_mulVec,smul_mulVec,vecMulVec_mulVec]
    ext j
    simp only [Pi.smul_apply,Pi.add_apply,smul_eq_mul,
      show ∀ a b : ℝ, MulOpposite.op a • b = a*b from fun a b => mul_comm b a]
  simp only [he,hby,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_add,sum_add_distrib,hmix,
    add_right_inj] at ht'
  by_contra hne
  have h0 := self_pos hne
  have h1 : (A *ᵥ z S) i * (t * (y ⬝ᵥ y)) ≠ 0 :=
    mul_ne_zero hi (mul_ne_zero hp.ne' h0.ne')
  simp [Pi.single_apply, mul_ite] at ht'
  split at ht'
  · have hh' := ha.lt i
    exact hh'.ne ((mul_eq_right₀ h1).mp ht'.symm)
  · exact (mul_ne_zero (ha.pos i).ne' h1) ht'.symm

end RA18.Contact
