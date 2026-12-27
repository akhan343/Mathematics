module
public import RA18.Replication
public import RA18.AllRanks
@[expose] public section
/-! Extremal weights force at least as many singular positive semidefinite
selections as there are rows. Contact vectors may be chosen arbitrarily. -/
open Matrix Finset Filter Topology
noncomputable section
namespace RA18.Contact
variable {ι : Type} [Fintype ι] {r : ℕ}

abbrev Choice (ι : Type) [Fintype ι] (r : ℕ) := {S : Finset ι // S.card = r}
def mass (w : ι → ℝ) := ∑ i, w i
def cost (A : Frame ι r) (w : ι → ℝ) (x : Fin r → ℝ) :=
  ∑ i, w i * ((A *ᵥ x) i)^2

omit [Fintype ι] in
def sample (A : Frame ι r) (S : Finset ι) (x : Fin r → ℝ) :=
  ∑ i ∈ S, ((A *ᵥ x) i)^2

def Covers (A : Frame ι r) (w : ι → ℝ) (S : Choice ι r) :=
  ∀ x, cost A w x ≤ sample A S.val x

def Feasible (A : Frame ι r) (w : ι → ℝ) :=
  (∀ i, 0 ≤ w i) ∧ mass w ≤ 1 ∧
    ∀ S : Choice ι r, ∃ x, x ≠ 0 ∧ sample A S.val x ≤ cost A w x

def magnitude (w : ι → ℝ) := ∑ i, (w i)^2
def Optimal (A : Frame ι r) (w : ι → ℝ) :=
  Feasible A w ∧ ∀ v, Feasible A v →
    mass w ≤ mass v ∧ (mass v = mass w → magnitude v ≤ magnitude w)

lemma feasible_compact (A : Frame ι r) : IsCompact {w | Feasible A w} := by
  classical
  let : CompactSpace ↥(Metric.sphere (0 : Fin r → ℝ) 1) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have hc (S : Choice ι r) :
      IsClosed {w | ∃ x, x ≠ 0 ∧ sample A S.val x ≤ cost A w x} := by
    let R : Set ((ι → ℝ) × ↥(Metric.sphere (0 : Fin r → ℝ) 1)) := {p | sample A S.val p.2.val ≤ cost A p.1 p.2.val}
    have hh : IsClosed R := by
      have h (i : ι) : Continuous (fun p : ((ι → ℝ) × ↥(Metric.sphere (0 : Fin r → ℝ) 1)) =>
          ((A *ᵥ p.2.val) i)^2) := by
        apply Continuous.pow
        exact (continuous_apply i).comp (A.mulVecLin.continuous_of_finiteDimensional.comp
          (continuous_subtypeVal.comp continuous_snd))
      exact isClosed_le (continuous_finsetSum _ (fun i _ => h i))
        (continuous_finsetSum _ (fun i _ =>
          ((continuous_apply i).comp continuous_fst).mul (h i)))
    convert (isClosedMap_fst_of_compactSpace R hh) using 1
    ext w
    constructor
    · rintro ⟨x,hx,hl⟩
      have hnorm := norm_pos_iff.mpr hx
      let y := ‖x‖⁻¹ • x
      have hy : y ∈ Metric.sphere (0 : Fin r → ℝ) 1 := by
        simp [y,norm_smul,hx]
      refine ⟨(w,⟨y,hy⟩),?_,rfl⟩
      change sample A S.val y ≤ cost A w y
      unfold sample cost y
      simp only [mulVec_smul,Pi.smul_apply,smul_eq_mul,mul_pow,← mul_sum]
      have he (i : ι) : w i * ((‖x‖⁻¹)^2 * ((A *ᵥ x) i)^2) =
          (‖x‖⁻¹)^2 * (w i * ((A *ᵥ x) i)^2) := by ring
      simp only [he,← mul_sum]
      exact mul_le_mul_of_nonneg_left hl (sq_nonneg _)
    rintro ⟨⟨w,x⟩,h,rfl⟩
    refine ⟨x.val,?_,h⟩
    intro he
    have hx := x.property
    simp [he] at hx
  have hclosed : IsClosed {w | Feasible A w} := by
    unfold Feasible
    simp only [Set.ofPred_and,Set.ofPred_forall]
    exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
      ((isClosed_le (show Continuous (mass (ι := ι)) by unfold mass; fun_prop)
        continuous_const).inter (isClosed_iInter hc))
  refine (isCompact_Icc (a := (0:ι → ℝ)) (b := 1)).of_isClosed_subset hclosed ?_
  rintro w ⟨hw,hs,_⟩
  exact ⟨hw,fun i => (single_le_sum (s := univ) (f := w) (fun j _ => hw j)
    (mem_univ i)).trans hs⟩

lemma shrink (A : Frame ι r) (u : ι → ℝ) (hu : ∀ i, 0 < u i) (hs : mass u = 1)
    (h : ¬ Weighted A u) : ∃ w, Feasible A w ∧ mass w < 1 := by
  classical
  have he : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ S : Choice ι r, ∃ x, x ≠ 0 ∧
      sample A S.val x ≤ cost A ((1-t) • u) x := by
    rw [eventually_all]
    intro S
    obtain ⟨x,hx⟩ : ∃ x, sample A S.val x < cost A u x := by
      by_contra! hh
      exact h ⟨S.val,S.property.le,hh⟩
    have hc : Continuous (fun t : ℝ => cost A ((1-t) • u) x) := by
      unfold cost; fun_prop
    have hh := (hc.tendsto 0).eventually (lt_mem_nhds (show sample A S.val x <
      cost A ((1-(0:ℝ)) • u) x by simpa using hx))
    filter_upwards [hh.filter_mono nhdsWithin_le_nhds] with t ht
    refine ⟨x,?_,le_of_lt ht⟩
    intro hx0
    simp [hx0,sample,cost] at hx
  have h0 : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have h1 : ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1 :=
    (eventually_lt_nhds (show (0:ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds
  obtain ⟨t,ht,ht0,ht1⟩ := (he.and (h0.and h1)).exists
  change 0 < t at ht0
  change t < 1 at ht1
  have hl : mass ((1-t) • u) < 1 := by
    simp only [mass,Pi.smul_apply,smul_eq_mul,← mul_sum,show ∑ i, u i = 1 from hs]
    linarith
  exact ⟨_,⟨fun i => mul_nonneg (sub_nonneg.mpr ht1.le) (hu i).le,hl.le,ht⟩,hl⟩

lemma optimum (A : Frame ι r) (u : ι → ℝ) (hu : ∀ i, 0 < u i) (hs : mass u = 1)
    (h : ¬ Weighted A u) : ∃ w, Optimal A w ∧ mass w < 1 := by
  obtain ⟨v,hv,hl⟩ := shrink A u hu hs h
  obtain ⟨w,hw,hmin⟩ := (feasible_compact A).exists_isMinOn ⟨v,hv⟩
    (show ContinuousOn mass _ by unfold mass; fun_prop)
  have hc := (feasible_compact A).inter_right (isClosed_eq
    (show Continuous (mass (ι := ι)) by unfold mass; fun_prop) (continuous_const (y := mass w)))
  obtain ⟨z,⟨hz,he⟩,hmax⟩ := hc.exists_isMaxOn ⟨w,hw,rfl⟩
    (show ContinuousOn magnitude _ by unfold magnitude; fun_prop)
  change mass z = mass w at he
  exact ⟨z,⟨hz,fun a ha => ⟨he.trans_le (hmin ha),
    fun he' => hmax ⟨ha,he'.trans he⟩⟩⟩,he.trans_lt ((hmin hv).trans_lt hl)⟩

variable {A : Frame ι r} {w : ι → ℝ}

abbrev Hit (A : Frame ι r) (w : ι → ℝ) := {S : Choice ι r // Covers A w S}

def Nulls (A : Frame ι r) (w : ι → ℝ) (z : Hit A w → Fin r → ℝ) :=
  ∀ S, z S ≠ 0 ∧ sample A S.val.val (z S) = cost A w (z S)

lemma Feasible.nulls (h : Feasible A w) : ∃ z, Nulls A w z := by
  have he (S : Hit A w) : ∃ x, x ≠ 0 ∧ sample A S.val.val x = cost A w x := by
    obtain ⟨x,hx,hl⟩ := h.2.2 S.val
    exact ⟨x,hx,le_antisymm hl (S.property x)⟩
  choose z hz using he
  exact ⟨z,hz⟩

def step (w d : ι → ℝ) (t : ℝ) := w + t • d

lemma step_cost (d : ι → ℝ) (x : Fin r → ℝ) (t : ℝ) :
    cost A (step w d t) x = cost A w x + t * cost A d x := by
  simp only [step,cost,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,mul_assoc,
    sum_add_distrib,mul_sum]

lemma step_mass (d : ι → ℝ) (t : ℝ) :
    mass (step w d t) = mass w + t * mass d := by
  simp only [step,mass,Pi.add_apply,Pi.smul_apply,smul_eq_mul,sum_add_distrib,mul_sum]

lemma perturb (hw : ∀ i, 0 < w i) (hs : mass w < 1)
    (z : Hit A w → Fin r → ℝ) (hz : Nulls A w z)
    (d : ι → ℝ) (hd : ∀ S, 0 ≤ cost A d (z S)) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, Feasible A (step w d t) := by
  classical
  have hu : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i, 0 ≤ step w d t i := by
    rw [eventually_all]
    intro i
    have h : Continuous (fun t => step w d t i) := by unfold step; fun_prop
    exact ((h.continuousWithinAt.eventually (eventually_gt_nhds
      (show 0 < step w d 0 i by simpa [step] using hw i)))).mono fun _ he => le_of_lt he
  have hm : ∀ᶠ t : ℝ in 𝓝[>] 0, mass (step w d t) < 1 := by
    have h : Continuous (fun t => mass (step w d t)) := by unfold mass step; fun_prop
    exact h.continuousWithinAt.eventually (eventually_lt_nhds (by simpa [step] using hs))
  have hv : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ S : Choice ι r,
      ∃ x, x ≠ 0 ∧ sample A S.val x ≤ cost A (step w d t) x := by
    rw [eventually_all]
    intro S
    by_cases hc : Covers A w S
    · let s : Hit A w := ⟨S,hc⟩
      filter_upwards [show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin] with t ht
      refine ⟨z s,(hz s).1,?_⟩
      rw [step_cost]
      exact (hz s).2.trans_le (le_add_of_nonneg_right (mul_nonneg ht.le (hd s)))
    unfold Covers at hc
    push Not at hc
    obtain ⟨x,hx⟩ := hc
    have h : Continuous (fun t => cost A (step w d t) x) := by unfold cost step; fun_prop
    have hg := h.continuousWithinAt (s := Set.Ioi 0) (x := 0)
    filter_upwards [hg.eventually (eventually_gt_nhds (by simpa [step] using hx))] with t ht
    refine ⟨x,?_,le_of_lt ht⟩
    intro he
    simp [he,sample,cost] at hx
  filter_upwards [hu,hm,hv] with t h1 h2 h3
  exact ⟨h1,h2.le,h3⟩

lemma descent (ho : Feasible A w ∧ ∀ v, Feasible A v → mass w ≤ mass v) (hw : ∀ i, 0 < w i) (hs : mass w < 1)
    (z : Hit A w → Fin r → ℝ) (hz : Nulls A w z)
    (d : ι → ℝ) (hd : ∀ S, 0 ≤ cost A d (z S)) : 0 ≤ mass d := by
  obtain ⟨t,ht,hp⟩ := ((perturb hw hs z hz d hd).and
    (show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin)).exists
  have h := ho.2 _ ht
  rw [step_mass,le_add_iff_nonneg_right] at h
  exact nonneg_of_mul_nonneg_right h hp

lemma displace (ho : Optimal A w) (hw : ∀ i, 0 < w i) (hs : mass w < 1)
    (z : Hit A w → Fin r → ℝ) (hz : Nulls A w z)
    (d : ι → ℝ) (hd : ∀ S, 0 ≤ cost A d (z S)) : 0 ≤ mass d :=
  descent ⟨ho.1,fun v hv => (ho.2 v hv).1⟩ hw hs z hz d hd

theorem rigidity (ho : Optimal A w) (hw : ∀ i, 0 < w i) (hs : mass w < 1)
    (z : Hit A w → Fin r → ℝ) (hz : Nulls A w z)
    (d : ι → ℝ) (hd : ∀ S, cost A d (z S) = 0) : d = 0 := by
  have hn (S) : cost A (-d) (z S) = 0 := by simpa [cost] using hd S
  have h1 := displace ho hw hs z hz d (fun S => (hd S).ge)
  have h2 := displace ho hw hs z hz (-d) (fun S => (hn S).ge)
  have hm : mass d = 0 := le_antisymm (by simpa [mass] using h2) h1
  obtain ⟨t,⟨ht,ht'⟩,hp⟩ := (((perturb hw hs z hz d (fun S => (hd S).ge)).and
    (perturb hw hs z hz (-d) (fun S => (hn S).ge))).and
    (show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin)).exists
  have h3 := (ho.2 _ ht).2 (by rw [step_mass,hm,mul_zero,add_zero])
  have h4 := (ho.2 _ ht').2 (by rw [step_mass,show mass (-d) = 0 by simpa [mass] using hm,
    mul_zero,add_zero])
  by_contra hne
  have hd' : 0 < magnitude d := by simpa [magnitude,dotProduct,sq] using self_pos hne
  have he : magnitude (step w d t) + magnitude (step w (-d) t) =
      2 * magnitude w + 2*t^2*magnitude d := by
    simp only [magnitude,step,Pi.add_apply,Pi.smul_apply,Pi.neg_apply,smul_eq_mul,
      mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  linarith [show 0 < 2*t^2*magnitude d by positivity]

open scoped Classical

theorem counting (ho : Optimal A w) (hw : ∀ i, 0 < w i) (hs : mass w < 1) :
    Fintype.card ι ≤ Fintype.card (Hit A w) := by
  obtain ⟨z,hz⟩ := ho.1.nulls
  let H : Matrix (Hit A w) ι ℝ := Matrix.of fun S i => ((A *ᵥ z S) i)^2
  have hi : Function.Injective H.mulVecLin := by
    intro a b hab
    apply sub_eq_zero.mp
    apply rigidity ho hw hs z hz
    intro S
    have hh : H *ᵥ (a-b) = 0 := by
      rw [mulVec_sub]
      exact sub_eq_zero.mpr hab
    simpa only [H,mulVec,dotProduct,cost,of_apply,Pi.zero_apply,mul_comm] using congrFun hh S
  simpa [Module.finrank_pi] using LinearMap.finrank_le_finrank_of_injective hi

variable {m R : ℕ}

lemma surviving (hm : below R m) (hc : Fintype.card ι = m) (hb : r ≤ R)
    (hr : r < m) {u : ι → ℝ} (hu : ∀ i, 0 < u i) (hl : ∀ i, u i < 1)
    (ht : ∑ i, u i = 1) (ha : Critical A u)
    (i : ι) (x : Fin r → ℝ) (hx : x ≠ 0) :
    ∃ j, j ≠ i ∧ (A *ᵥ x) j ≠ 0 := by
  let k := m-r
  have hk : Fintype.card ι = r+k := by unfold k; omega
  obtain ⟨N,hN,ho⟩ := kernel_frame A hk.ge
  have hv : ¬ Weighted (rescale N u) u := fun h => ha.2.2.2 (complement_at A N hk hN ho u hu hl h)
  have hd := minimal_rigid _ hm hc (show window R m k by unfold window; omega)
    u (fun i => (hu i).le) ht.le hv
  have hn := (rigid_independent hd).ne_zero i
  by_contra! he
  have hi : (A *ᵥ x) i ≠ 0 := by
    intro hz
    apply hx
    apply ha.1
    rw [mulVec_zero]
    exact funext fun j => if hj : j = i then hj ▸ hz else he j hj
  have hn0 : Nᵀ *ᵥ (A *ᵥ x) = 0 := by
    rw [mulVec_mulVec,← transpose_transpose A,← transpose_mul,ho,
      transpose_zero,zero_mulVec]
  have hi0 (a : Fin k) : N i a = 0 := by
    have h := congrFun hn0 a
    change ∑ j, N j a * (A *ᵥ x) j = 0 at h
    rw [sum_eq_single i (fun j _ hj => by rw [he j hj,mul_zero]) (by simp)] at h
    exact (mul_eq_zero.mp h).resolve_right hi
  apply hn
  ext p
  induction p using Sym2.inductionOn with
  | _ a b => simp [products,rescale,hi0]

lemma forbidden (hf : Feasible A w) (hr : r ≤ Fintype.card ι) (s t : Finset ι)
    (ht : t.card ≤ r) (v : ι → ℝ)
    (hv : ∀ x, x ≠ 0 → cost A w x < ∑ i ∈ s, v i * ((A *ᵥ x) i)^2)
    (he : ∀ x, ∑ i ∈ s, v i * ((A *ᵥ x) i)^2 ≤ sample A t x) : False := by
  obtain ⟨S,hS,_,hc⟩ := exists_subsuperset_card_eq (subset_univ t) ht (by rwa [card_univ])
  obtain ⟨x,hx,hl⟩ := hf.2.2 ⟨S,hc⟩
  exact ((hv x hx).trans_le ((he x).trans
    (sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => sq_nonneg _)))).not_ge hl

def inflate (w : ι → ℝ) (i : ι) := w i + (1-mass w)/(Fintype.card ι:ℝ)

lemma inflation (hp : 0 < Fintype.card ι) (hf : Feasible A w) (hs : mass w < 1) :
    (∀ i, w i < inflate w i) ∧ (∀ i, 0 ≤ inflate w i) ∧ ∑ i, inflate w i = 1 := by
  have hh : 0 < (Fintype.card ι:ℝ) := by exact_mod_cast hp
  have h (i) : w i < inflate w i := lt_add_of_pos_right _ (div_pos (sub_pos.mpr hs) hh)
  refine ⟨h,fun i => (hf.1 i).trans (h i).le,?_⟩
  simp only [inflate,mass,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,mul_div_cancel₀ _ hh.ne']
  ring

lemma positive (hm : below R m) (hc : Fintype.card ι = m) (hb : r ≤ R)
    (hr : r < m) {u : ι → ℝ} (hu : ∀ i, 0 < u i) (hl : ∀ i, u i < 1)
    (ht : ∑ i, u i = 1) (ha : Critical A u) (hf : Feasible A w) (hs : mass w < 1) :
    ∀ i, 0 < w i := by
  intro i
  refine (hf.1 i).lt_of_ne fun he => ?_
  obtain ⟨h1,h2,h3⟩ := inflation (by omega) hf hs
  have h4 : ∑ j ∈ univ.erase i, inflate w j ≤ 1 := by
    rw [sum_erase_eq_sub (mem_univ i),h3]
    exact sub_le_self _ (h2 _)
  obtain ⟨t,ht',hx⟩ := deletion A hm hc (.inl hb) (univ.erase i)
    (by rw [card_erase_of_mem (mem_univ i),card_univ]; omega) _ (fun j _ => h2 j) h4
  apply forbidden hf (by omega) (univ.erase i) t ht' (inflate w) _ hx
  intro x hx'
  obtain ⟨j,hji,hj⟩ := surviving hm hc hb hr hu hl ht ha i x hx'
  unfold cost
  rw [← add_sum_erase _ _ (mem_univ i),← he,zero_mul,zero_add]
  exact sum_lt_sum (fun a _ => mul_le_mul_of_nonneg_right (h1 a).le (sq_nonneg _))
    ⟨j,mem_erase.mpr ⟨hji,mem_univ _⟩,mul_lt_mul_of_pos_right (h1 j) (sq_pos_of_ne_zero hj)⟩


open Volume

lemma mass_lower (hr : 3 ≤ r) (ha : full A) (hw : ∀ i, 0 < w i) (hf : Feasible A w) :
    21 / (8*r:ℝ) < mass w := by
  by_contra! hn
  obtain ⟨S,hS,hp⟩ := weighted_budget_strict hr A ha w hw
    (fun T _ => (sum_le_sum_of_subset_of_nonneg (subset_univ Tᶜ)
      (fun i _ _ => (hw i).le)).trans hn)
  obtain ⟨x,hx,he⟩ := hf.2.2 ⟨S,hS⟩
  have h := hp.dotProduct_mulVec_pos hx
  rw [star_trivial,sub_mulVec,dotProduct_sub,sub_pos,gram_sq,sum_mulVec,dotProduct_sum] at h
  apply he.not_gt
  refine lt_of_eq_of_lt ?_ h
  unfold cost
  apply sum_congr rfl
  intro i _
  rw [smul_mulVec,vecMulVec_mulVec,dotProduct_smul,dotProduct_smul,
    dotProduct_comm x (A i),sq]
  rfl

def Obstruction (R m : ℕ) : Prop :=
  ∃ (r : ℕ) (ι : Type) (_ : Fintype ι), Fintype.card ι = m ∧
    3 ≤ r ∧ r ≤ R ∧ 2*r ≤ m ∧ m ≤ (r+1).choose 2 ∧
    ∃ (A : Frame ι r) (w : ι → ℝ),
    full A ∧ Spherical A ∧ LinearIndependent ℝ (fun i => products (A i)) ∧
    (∀ i, 0 < w i) ∧ 21 / (8*r:ℝ) < mass w ∧ mass w < 1 ∧ Feasible A w ∧
    (∃ z, Nulls A w z) ∧ m ≤ Fintype.card (Hit A w) ∧
    ∀ z, Nulls A w z → ∀ d,
      ((∀ S, cost A d (z S) = 0) → d = 0) ∧ ((∀ S, 0 ≤ cost A d (z S)) → 0 ≤ mass d)

theorem of_critical (hm : below R m) (hc : Fintype.card ι = m) (hr : 3 ≤ r)
    (hb : r ≤ R) (hd : 2*r ≤ m) (hm' : m ≤ (r+1).choose 2)
    {u : ι → ℝ} (hu : ∀ i, 0 < u i) (hl : ∀ i, u i < 1)
    (ht : ∑ i, u i = 1) (ha : Critical A u) : Obstruction R m := by
  obtain ⟨w,ho,hs⟩ := optimum A u hu ht ha.2.2.2
  have hw := positive hm hc hb (by omega) hu hl ht ha ho.1 hs
  exact ⟨r,ι,inferInstance,hc,hr,hb,hd,hm',A,w,ha.1,ha.2.1,ha.2.2.1,
    hw,mass_lower hr ha.1 hw ho.1,hs,ho.1,ho.1.nulls,hc ▸ counting ho hw hs,
    fun z hz d => ⟨rigidity ho hw hs z hz d,displace ho hw hs z hz d⟩⟩

theorem band_iff (R : ℕ) :
    Band R ↔ ∀ m, m ≤ (R+1).choose 2 → ¬ Obstruction R m := by
  constructor
  · intro h m _ hh
    obtain ⟨r,ι,inst,hc,hr,hb,hd,_,A,w,ha,_,_,_,_,hs,hf,_⟩ := hh
    obtain ⟨h1,h2,h3⟩ := inflation (by omega) hf hs
    obtain ⟨t,ht,he⟩ := weighted_of_uniform A ha (by omega)
      (fun n hn => h n r (by omega) hn (by omega)) (inflate w) h2 h3.le
    apply forbidden hf (by omega) univ t ht (inflate w) _ he
    intro x hx
    obtain ⟨i,hi⟩ : ∃ i, (A *ᵥ x) i ≠ 0 := by
      by_contra! hn
      exact hx (ha (by rw [mulVec_zero]; exact funext hn))
    exact sum_lt_sum (fun a _ => mul_le_mul_of_nonneg_right (h1 a).le (sq_nonneg _))
      ⟨i,mem_univ _,mul_lt_mul_of_pos_right (h1 i) (sq_pos_of_ne_zero hi)⟩
  intro h
  by_contra hn
  have he : ∃ l, badSize R l := by
    rw [paired_iff] at hn
    push Not at hn
    obtain ⟨l,_,r,k,ι,inst,hc,hd,_,hb,_,B,N,u,hp,_,ht,_,_,ha,_⟩ := hn
    exact ⟨l,r,ι,inst,hc,by unfold window; omega,B,u,fun i => (hp i).le,ht.le,ha.2.2.2⟩
  let l := Nat.find he
  have hm : below R l := fun _ => Nat.find_min he
  obtain ⟨r,k,ι,inst,hc,hd,hr,hb,hl,B,N,u,hp,hu,ht,_,_,ha,hn'⟩ :=
    minimal_paired hm (Nat.find_spec he)
  apply h l (hl.trans (Nat.choose_le_choose 2 (Nat.add_le_add_right hb 1)))
  rcases le_total r k with e|e
  · rw [min_eq_left e] at hl
    exact of_critical hm hc (by omega) (by omega) (by omega) hl hp hu ht ha
  rw [min_eq_right e] at hl
  exact of_critical hm hc (by omega) (by omega) (by omega) hl hp hu ht hn'

theorem three : Band 3 ↔ ¬ Obstruction 3 6 := by
  rw [band_iff]
  constructor
  · exact fun h => h 6 (by decide)
  intro h m hm hp
  have hl : 6 ≤ m := by
    obtain ⟨r,ι,inst,_,hr,_,hd,_⟩ := hp
    omega
  have he : m = 6 := le_antisymm (hm.trans (by decide)) hl
  exact h (he ▸ hp)

#print axioms counting
#print axioms rigidity
#print axioms band_iff
#print axioms three
end RA18.Contact

