module
public import RA18.Contact
@[expose] public section
/-! Strict positivity at a full symmetric design, with arbitrary contact probes. -/
open Matrix Finset Filter Topology
open scoped Classical
noncomputable section
namespace RA18.Contact
variable {ι : Type} [Fintype ι] {r : ℕ} {A : Frame ι r} {w : ι → ℝ}

def target (A : Frame ι r) (d : ι → ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  ∑ i, d i • vecMulVec (A i) (A i)

def BasisDesign (A : Frame ι r) : Prop :=
  LinearIndependent ℝ (fun i => products (A i)) ∧ Fintype.card ι = (r+1).choose 2

def Minimum (A : Frame ι r) (w : ι → ℝ) : Prop :=
  Feasible A w ∧ ∀ v, Feasible A v → mass w ≤ mass v

lemma target_value (A : Frame ι r) (d : ι → ℝ) (x : Fin r → ℝ) :
    x ⬝ᵥ (target A d *ᵥ x) = cost A d x := by
  rw [target,sum_mulVec,dotProduct_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [smul_mulVec,vecMulVec_mulVec,dotProduct_smul,dotProduct_smul,
    dotProduct_comm x (A i),sq]
  rfl

lemma target_outer (A : Frame ι r) (d : ι → ℝ) (j k : Fin r) :
    target A d j k = (∑ i, d i • products (A i)) s(j,k) := by
  simp [target,products,vecMulVec,Matrix.sum_apply,Finset.sum_apply]

lemma target_zero (ha : BasisDesign A) (d : ι → ℝ) (h : target A d = 0) : d = 0 := by
  have he : ∑ i, d i • products (A i) = 0 := by
    ext p
    induction p using Sym2.inductionOn with
    | _ a b => rw [← target_outer,h]; rfl
  exact funext ((Fintype.linearIndependent_iff.mp ha.1) d he)

lemma represent (ha : BasisDesign A) (hs : Spherical A) (y : Fin r → ℝ) (hy : y ≠ 0) :
    ∃ e : ι → ℝ, 0 < mass e ∧ target A e = vecMulVec y y := by
  have hspan := ha.1.span_eq_top_of_card_eq_finrank' (by simpa [Module.finrank_pi,Sym2.card] using ha.2)
  obtain ⟨e,he⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ
    (v := fun i => products (A i)) (x := products y)).mp (by rw [hspan]; trivial)
  have h (a b : Fin r) := congrFun he s(a,b)
  refine ⟨e,?_,?_⟩
  · obtain ⟨F,hp,hf⟩ := hs
    have heq : ∑ i, e i • outer (A i) = outer y := by
      ext a b
      simpa [Finset.sum_apply,products,outer] using h a b
    have he' := hp y hy
    rw [← heq,map_sum] at he'
    simpa only [mass,map_smul,hf,smul_eq_mul,mul_one] using he'
  ext a b
  rw [target_outer,he]
  rfl

open Volume
lemma annihilate (S : Choice ι r) (h : Covers A w S) (x : Fin r → ℝ)
    (hx : sample A S.val x = cost A w x) :
    realGram A S.val *ᵥ x = target A w *ᵥ x := by
  have hs : (realGram A S.val - target A w).PosSemidef := by
    rw [posSemidef_iff_dotProduct_mulVec]
    constructor
    · ext a b
      simp [realGram,target,vecMulVec,Matrix.sum_apply,mul_comm]
    intro y
    rw [star_trivial,sub_mulVec,dotProduct_sub,sub_nonneg,target_value,gram_sq]
    exact h y
  apply sub_eq_zero.mp
  rw [← sub_mulVec,← hs.dotProduct_mulVec_zero_iff,star_trivial,sub_mulVec,
    dotProduct_sub,target_value,gram_sq]
  exact sub_eq_zero.mpr hx

lemma probes_span (ha : BasisDesign A) (hg : Spherical A) (ho : Minimum A w)
    (hw : ∀ i, 0 < w i) (hs : mass w < 1)
    (z : Hit A w → Fin r → ℝ) (hz : Nulls A w z)
    (y : Fin r → ℝ) (hy : ∀ S, y ⬝ᵥ z S = 0) : y = 0 := by
  by_contra hn
  obtain ⟨e,hp,he⟩ := represent ha hg y hn
  have h := descent ho hw hs z hz (-e) (fun S => by
    have eq := target_value A e (z S)
    rw [he,vecMulVec_mulVec,hy S,MulOpposite.op_zero,zero_smul,dotProduct_zero] at eq
    simp only [cost,Pi.neg_apply,neg_mul,sum_neg_distrib]
    change 0 ≤ -cost A e (z S)
    exact neg_nonneg.mpr eq.ge)
  exact hp.not_ge (by simpa [mass] using h)


theorem strict (ha : BasisDesign A) (hg : Spherical A) (ho : Minimum A w)
    (hw : ∀ i, 0 < w i) (hs : mass w < 1)
    (z : Hit A w → Fin r → ℝ) (hz : Nulls A w z)
    (d : ι → ℝ) (hd : ∀ S, 0 ≤ cost A d (z S)) (hd' : mass d ≤ 0) :
    d = 0 := by
  have hm := le_antisymm hd' (descent ho hw hs z hz d hd)
  have he : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ S : Choice ι r,
      Covers A (step w d t) S → Covers A w S := by
    rw [eventually_all]
    intro S
    by_cases hc : Covers A w S
    · exact Eventually.of_forall fun _ _ => hc
    obtain ⟨x,hx⟩ : ∃ x, sample A S.val x < cost A w x := by
      unfold Covers at hc
      simpa using hc
    have h : Continuous (fun t => cost A (step w d t) x) := by unfold cost step; fun_prop
    have hp := h.continuousWithinAt (s := Set.Ioi 0) (x := 0)
    filter_upwards [hp.eventually (eventually_gt_nhds (by simpa [step] using hx))] with t ht hh
    exact False.elim (ht.not_ge (hh x))
  have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i, 0 < step w d t i := by
    rw [eventually_all]
    intro i
    have h : Continuous (fun t => step w d t i) := by unfold step; fun_prop
    exact h.continuousWithinAt.eventually (eventually_gt_nhds (by simpa [step] using hw i))
  obtain ⟨t,hf,ht,hu,hcov⟩ := ((perturb hw hs z hz d hd).and
    ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and (hp.and he))).exists
  let v := step w d t
  have hv : mass v = mass w := by rw [show v = _ from rfl,step_mass,hm,mul_zero,add_zero]
  have hom : Minimum A v := ⟨hf,fun u h => hv.trans_le (ho.2 u h)⟩
  let g : Hit A v → Hit A w := fun S => ⟨S.val,hcov S.val S.property⟩
  have hg' : Nulls A v (z ∘ g) := by
    intro S
    refine ⟨(hz (g S)).1,le_antisymm ?_ (S.property _)⟩
    rw [Function.comp_apply]
    change _ ≤ cost A (step w d t) (z (g S))
    rw [step_cost]
    exact (hz (g S)).2.trans_le (le_add_of_nonneg_right (mul_nonneg ht.le (hd (g S))))
  apply target_zero ha
  ext i j
  have hi : target A d i = 0 := by
    apply probes_span ha hg hom hu (hv.trans_lt hs) _ hg'
    intro S
    have h1 := annihilate (g S).val (g S).property (z (g S)) (hz (g S)).2
    have h2 := annihilate S.val S.property (z (g S)) (hg' S).2
    have eq : target A v = target A w + t • target A d := by
      simp only [target,v,step,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_smul,smul_sum,
        sum_add_distrib,mul_smul]
    rw [eq,add_mulVec,smul_mulVec] at h2
    have h3 := add_left_cancel (show target A w *ᵥ z (g S) + t • (target A d *ᵥ z (g S)) =
        target A w *ᵥ z (g S) + 0 from h2.symm.trans (h1.trans (add_zero _).symm))
    have h4 := (smul_eq_zero.mp h3).resolve_left ht.ne'
    exact congrFun h4 i
  exact congrFun hi j

private def lift (L : Matrix κ ι ℝ) : (ι → ℝ) →ₗ[ℝ] (Option κ → ℝ) where
  toFun d := fun t => Option.elim t (-(mass d)) fun j => (L *ᵥ d) j
  map_add' d e := by
    ext t; cases t <;> simp [mass,sum_add_distrib,mulVec_add,add_comm]
  map_smul' c d := by
    ext t; cases t <;> simp [mass,← mul_sum,mulVec_smul]

private lemma positive_dual {κ : Type} [Fintype κ] (L : Matrix κ ι ℝ)
    (h : ∀ d, (∀ j, 0 ≤ (L *ᵥ d) j) → mass d ≤ 0 → d = 0) :
    ∃ α : κ → ℝ, (∀ j, 0 < α j) ∧ ∀ i, ∑ j, α j * L j i = 1 := by
  let K := {v : Option κ → ℝ | 0 ≤ v ∧ ∑ i, v i = 1}
  have hk : IsCompact K := by
    refine (isCompact_Icc (a := (0:Option κ → ℝ)) (b := 1)).of_isClosed_subset ?_ ?_
    · exact (isClosed_le continuous_const continuous_id).inter
        (isClosed_eq (show Continuous (fun v : Option κ → ℝ => ∑ i, v i) by fun_prop) continuous_const)
    rintro x ⟨hx,he⟩
    exact ⟨hx,fun i => (single_le_sum (s := univ) (f := x) (fun j _ => hx j) (mem_univ i)).trans_eq he⟩
  have hc : Convex ℝ K := by
    rintro x ⟨hx,he⟩ y ⟨hy,hf⟩ a b ha hb hab
    refine ⟨add_nonneg (smul_nonneg ha hx) (smul_nonneg hb hy),?_⟩
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,sum_add_distrib,← mul_sum,he,hf,mul_one,hab]
  have disj : Disjoint (↑(lift L).range : Set (Option κ → ℝ)) K := by
    rw [Set.disjoint_left]
    rintro _ ⟨d,rfl⟩ ⟨hp,hs⟩
    have he := h d (fun j => hp (some j)) (neg_nonneg.mp (hp none))
    simp [he] at hs
  obtain ⟨F,a,b,ha,hab,hb⟩ := geometric_hahn_banach_closed_compact
    (lift L).range.convex (lift L).range.isClosed_of_finiteDimensional
    hc hk disj
  have ha0 : 0 < a := by simpa using ha 0 (lift L).range.zero_mem
  let e : Option κ → Option κ → ℝ := fun i j => if i = j then 1 else 0
  have hp (j) : 0 < F (e j) :=
    ha0.trans (hab.trans (hb (e j) ⟨fun _ => by unfold e; split <;> norm_num,by simp [e]⟩))
  refine ⟨fun j => F (e (some j)) / F (e none),fun j => div_pos (hp _) (hp _),fun i => ?_⟩
  let v := (∑ j : κ, L j i • e (some j)) - e none
  have hv : v ∈ (lift L).range := by
    refine ⟨fun u => if i = u then 1 else 0,?_⟩
    ext j
    cases j <;> simp [lift,mass,v,Finset.sum_apply,e,mulVec,dotProduct]
  have hz : F v = 0 := by
    by_contra hn
    have hh := ha _ ((lift L).range.smul_mem (a / F v) hv)
    rw [map_smul,smul_eq_mul,div_mul_cancel₀ a hn] at hh
    exact (lt_irrefl a) hh
  simp only [v,map_sub,map_sum,map_smul,smul_eq_mul,sub_eq_zero] at hz
  simp_rw [div_mul_eq_mul_div,← sum_div,mul_comm (F _) (L _ i)]
  exact div_eq_of_eq_mul (hp none).ne' (by rw [one_mul]; exact hz)


def Strength (A : Frame ι r) (w : ι → ℝ) : Prop :=
  ∀ z, Nulls A w z →
    (∀ d : ι → ℝ, (∀ S, 0 ≤ cost A d (z S)) → mass d ≤ 0 → d = 0) ∧
    ∃ α : Hit A w → ℝ, (∀ S, 0 < α S) ∧
      (∀ i, ∑ S, α S * ((A *ᵥ z S) i)^2 = 1) ∧
      ∀ F : (Fin r → Fin r → ℝ) →ₗ[ℝ] ℝ,
      (∀ i, F (outer (A i)) = 1) →
      ∀ y, F (outer y) = ∑ S, α S * (y ⬝ᵥ z S)^2

theorem strength (ha : BasisDesign A) (hg : Spherical A) (ho : Minimum A w)
    (hw : ∀ i, 0 < w i) (hs : mass w < 1) : Strength A w := by
  intro z hz
  have hd := strict ha hg ho hw hs z hz
  let L : Matrix (Hit A w) ι ℝ := Matrix.of fun S i => ((A *ᵥ z S) i)^2
  have h (d) (S) : (L *ᵥ d) S = cost A d (z S) := by
    simp only [L,mulVec,dotProduct,cost,of_apply,mul_comm]
  obtain ⟨α,hp,he⟩ := positive_dual L (by simp only [h]; exact hd)
  refine ⟨hd,α,hp,he,?_⟩
  intro F hf y
  have hspan := ha.1.span_eq_top_of_card_eq_finrank' (by simpa [Module.finrank_pi,Sym2.card] using ha.2)
  obtain ⟨d,hv⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ
    (v := fun i => products (A i)) (x := products y)).mp (by rw [hspan]; trivial)
  have h1 (a b : Fin r) := congrFun hv s(a,b)
  have heq : ∑ i, d i • outer (A i) = outer y := by
    ext a b
    simpa [Finset.sum_apply,products,outer] using h1 a b
  have ht : target A d = vecMulVec y y := by
    ext a b
    rw [target_outer,hv]
    rfl
  have hs' (S) : (y ⬝ᵥ z S)^2 = ∑ i, L S i * d i := by
    refine Eq.trans ?_ ((target_value A d (z S)).trans (h d S).symm)
    rw [ht,vecMulVec_mulVec,dotProduct_smul,dotProduct_comm y,sq]
    rfl
  rw [← heq,map_sum]
  simp only [map_smul,hf,smul_eq_mul,mul_one,hs',mul_sum,← mul_assoc]
  rw [sum_comm (s := (univ : Finset (Hit A w)))]
  simp only [← sum_mul,he,one_mul]

def TightSix : Prop :=
  ∃ (ι : Type) (_ : Fintype ι), Fintype.card ι = 6 ∧
    ∃ (A : Frame ι 3) (w : ι → ℝ), full A ∧ Spherical A ∧ BasisDesign A ∧
    (∀ i, 0 < w i) ∧ 7/8 < mass w ∧ mass w < 1 ∧ Feasible A w ∧
    (∃ z, Nulls A w z) ∧ 6 ≤ Fintype.card (Hit A w) ∧ Strength A w

theorem six_iff : Band 3 ↔ ¬ TightSix := by
  constructor
  · rw [three]
    rintro h ⟨ι,inst,hc,A,w,hf,hg,ha,hw,hl,hs,he,hz,hn,ht⟩
    apply h
    refine ⟨3,ι,inst,hc,le_rfl,le_rfl,le_rfl,by decide,A,w,hf,hg,ha.1,hw,
      by norm_num; linarith,hs,he,hz,hn,?_⟩
    intro z hz d
    have H := (ht z hz).1
    have hh (e) (h : ∀ S, 0 ≤ cost A e (z S)) : 0 ≤ mass e := by
      by_contra! hn
      rw [H e h hn.le] at hn
      simp [mass] at hn
    refine ⟨fun hm => H d (fun S => (hm S).ge) ?_,hh d⟩
    have h' := hh (-d) (fun S => by simpa [cost] using (hm S).le)
    simpa [mass] using h'
  rw [rank_three_band]
  intro h hp
  have hm : below 3 6 := by
    intro m hl hb
    obtain ⟨j,hj,_,r,k,ι,inst,_,he,hs,_⟩ := reduce_size hb
    omega
  obtain ⟨r,k,ι,inst,hc,hd,hr,_,_,A,N,u,hu,hl,ht,_,_,ha,_⟩ := hp
  have er : r = 3 := by omega
  subst r
  obtain ⟨w,ho,hs⟩ := optimum A u hu ht ha.2.2.2
  have hw := positive hm hc le_rfl (by decide) hu hl ht ha ho.1 hs
  have hb : BasisDesign A := ⟨ha.2.2.1,hc.trans (by decide)⟩
  have hw' := mass_lower le_rfl ha.1 hw ho.1
  apply h
  refine ⟨ι,inst,hc,A,w,ha.1,ha.2.1,hb,hw,?_,hs,ho.1,ho.1.nulls,hc ▸ counting ho hw hs,
    strength hb ha.2.1 ⟨ho.1,fun v hv => (ho.2 v hv).1⟩ hw hs⟩
  norm_num at hw'
  linarith

#print axioms strength
#print axioms six_iff
end RA18.Contact

