module
public import RA18.RecTwoPick
@[expose] public section

/-!
Selector assembly in the terminal values of the unnormalised-root
ternary recursion. The only external premise in the many-level result
is a nine-phase angle and cost choice. It is isolated in 'Angular'.
-/
open Complex
open scoped ComplexConjugate
noncomputable section
namespace RA18.RecTwo
set_option maxHeartbeats 900000
set_option linter.style.longLine false

def Pay (h K : ℝ) (b p : ℂ) :=
  ((1-1/(1+h))/K)*axial b p - (1/(1+h)*K)*axial (-b) p

def rate (h K : ℝ) := (1-1/(1+h))/K + 1/(1+h)*K

lemma rate_pos {h K : ℝ} (hh : 1 < h) (hk : 1 ≤ K) : 0 < rate h K := by
  have hp : 0 < h := by linarith
  have kp : 0 < K := by linarith
  have hh' : 0 < 1 - 1/(1+h) := sub_pos.mpr ((div_lt_one (by positivity)).mpr (by linarith))
  unfold rate
  positivity

lemma pay_mul {h K L : ℝ} (hh : 1 < h) (hk : 1 ≤ K) (hl : 1 ≤ L) (b p : ℂ) :
    rate h K * Pay (h/K^2) L b p = Pay h (K*L) b p := by
  obtain ⟨he,hf⟩ := composition hh hk hl
  unfold rate Pay
  rw [mul_sub,← mul_assoc,← mul_assoc _ _ (axial (-b) p),he,hf]

lemma pay_as_gain {h K : ℝ} (hh : 1 < h) (hk : 1 ≤ K) (b p : ℂ) :
    Pay h K b p = rate h K * gain (1/(1+h/K^2)) b p := by
  have hg : Pay (h/K^2) 1 b p = gain (1/(1+h/K^2)) b p := by
    simp only [Pay,gain,axial,neg_mul,neg_re]
    ring
  rw [← hg,pay_mul hh hk (le_refl _),mul_one]

lemma gain_mono {g h : ℝ} (hg : 0 ≤ g) (hgh : g ≤ h) (d p : ℂ) :
    gain (1/(1+g)) d p ≤ gain (1/(1+h)) d p := by
  have h₀ : 0 < 1+g := by positivity
  exact sub_le_sub_left (mul_le_mul_of_nonneg_right
    (one_div_le_one_div_of_le h₀ (by linarith)) (normSq_nonneg p)) _

def rot (ω : ℂ) := ![(1:ℂ),ω,ω^2]
def angle (ω : ℂ) (h : ℝ) (D : Tri) :=
  tilt (1-2*(1/(1+h))) (f0 (D 0) (D 1) (D 2))
    (f1 ω (D 0) (D 1) (D 2)) (f2 ω (D 0) (D 1) (D 2))

lemma cost_ge {ω : ℂ} {D : Tri} (hp : 0 < x0 D) : 1 ≤ cost ω D := by
  exact le_add_of_nonneg_right (div_nonneg (le_max_of_le_left (normSq_nonneg _)) hp.le)

lemma private_bound {ω : ℂ} (hw : Cube ω) {D : Tri} (hD : UnitRow D)
    {h G : ℝ} (hh : 1 < h) (hp : 0 < x0 D) (hc : cost ω D ≤ G)
    (hs : (G-1)/G < (1-2*(1/(1+h)))^2) :
    ‖f2 ω (D 0) (D 1) (D 2)‖ < 1-2*(1/(1+h)) := by
  have hp' : 0 < G := zero_lt_one.trans_le ((cost_ge hp).trans hc)
  have hs' : 0 ≤ (G-1) := by linarith [(cost_ge hp).trans hc]
  have hz : x2 ω D ≤ (G-1)/G := by
    have hc' : x2 ω D ≤ (G-1)*x0 D := by
      apply (div_le_iff₀ hp).mp
      apply le_trans (div_le_div_of_nonneg_right (le_max_right (x1 ω D) _) hp.le)
      unfold cost at hc
      linarith
    have hz₁ : x0 D + x1 ω D + x2 ω D = 1 := triple_norm hw (hD 0) (hD 1) (hD 2)
    have hz₂ : 0 ≤ x1 ω D := normSq_nonneg _
    apply (le_div_iff₀ hp').mpr
    linarith only [hc',mul_le_mul_of_nonneg_left (show x0 D ≤ 1-x2 ω D by linarith) hs']
  have ha : 0 < 1-2*(1/(1+h)) := by
    rw [← mul_div_assoc,mul_one]
    exact sub_pos.mpr ((div_lt_one (by linarith)).mpr (by linarith))
  have hw' := hz.trans_lt hs
  rw [x2,← Complex.sq_norm] at hw'
  nlinarith only [hw',ha]

lemma transfer {ω : ℂ} (hw : Cube ω) {D : Tri} (hD : UnitRow D)
    {h K G : ℝ} (hh : 1 < h) (hk : 1 ≤ K) (hp : 0 < x0 D)
    (hc : cost ω D ≤ G) (hs : (G-1)/G < (1-2*(1/(1+h)))^2)
    (hb : cost ω D ≤ phi h K) :
    ∃ b : ℂ, normSq b = 1 ∧ angle ω h D = (‖angle ω h D‖ : ℂ)*b ∧
      ∀ p q : ℂ, Pay h K b p ≤
        ∑ j, gain (1/(1+h)) (D j) (obs p q (rot ω j)) := by
  obtain ⟨b,hu,ha,hb⟩ := ternary_node hw (hD 0) (hD 1) (hD 2) hh hk hp
      (private_bound hw hD hh hp hc hs) hb
  refine ⟨b,by rw [← Complex.sq_norm,hu,one_pow],ha,fun p q => ?_⟩
  rw [Fin.sum_univ_three]
  exact hb p q

lemma gain_rotate (δ : ℝ) (d p : ℂ) : gain δ d (I*p) = gain δ (-d) p := by
  simp only [gain,axial,mul_pow,I_sq,normSq_mul,normSq_I,one_mul,
    mul_neg,neg_mul,neg_re]

lemma pay_rotate (h K : ℝ) (d p : ℂ) : Pay h K d (I*p) = Pay h K (-d) p := by
  simp only [Pay,axial,mul_pow,I_sq,normSq_mul,normSq_I,one_mul,
    mul_neg,neg_mul,neg_re, neg_neg]

lemma obs_rotate (p q t : ℂ) : obs (I*p) (I*q) t = I * obs p q t := by
  unfold obs
  ring

theorem one_layer {ω : ℂ} (hw : Cube ω) (D : Tri) (hD : UnitRow D) :
    ∃ b : ℂ, normSq b = 1 ∧ ∀ s : ℂ, (s=b ∨ s= -b) → ∃ B : Tri,
      Flip B D ∧ ∀ p q : ℂ, Pay 31 (226/100) s p ≤
        ∑ j, gain (1/(1+31)) (B j) (obs p q (rot ω j)) := by
  obtain ⟨B,hB,hx,hc⟩ := choose_three hw D hD
  obtain ⟨b,hb,_,h⟩ := transfer hw (hB.unit hD)
    (by norm_num : (1:ℝ)<31) (by norm_num : (1:ℝ)≤226/100) hx hc
    (by norm_num) (hc.trans (by norm_num [phi]))
  refine ⟨b,hb,?_⟩
  rintro s (rfl | rfl)
  · exact ⟨B,hB,h⟩
  · refine ⟨_,hB.neg,fun p q => ?_⟩
    simpa only [pay_rotate,obs_rotate,gain_rotate] using h (I*p) (I*q)


/-- The external angular condition for nine phases. It concerns only a
finite choice of signs, the resulting Fourier moduli and their directions. -/
def Angular (ω : ℂ) : Prop :=
  ∀ {H G M h : ℝ}, regime H G M → H ≤ h →
  ∀ D : Fin 3 → Tri, (∀ j, UnitRow (D j)) →
  ∃ B : Fin 3 → Tri, ∃ A : Tri, ∃ c : ℝ,
    (∀ j, Flip (B j) (D j) ∧ 0 < x0 (B j) ∧ cost ω (B j) ≤ c ∧
      angle ω h (B j) ≠ 0 ∧ angle ω h (B j) = (‖angle ω h (B j)‖ : ℂ)*A j) ∧
    0 < x0 A ∧ cost ω A ≤ 2 ∧ c * cost ω A ≤ G

lemma thresh_mono {H h : ℝ} (hH : 1 < H) (hh : H ≤ h) :
    (1-2*(1/(1+H)))^2 ≤ (1-2*(1/(1+h)))^2 := by
  have t : 0 ≤ 1-2*(1/(1+H)) := by
    rw [← mul_div_assoc,mul_one]
    exact sub_nonneg.mpr ((div_le_one (by linarith)).mpr (by linarith))
  exact pow_le_pow_left₀ t (sub_le_sub_left
    (mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by linarith)
      (show 1+H ≤ 1+h by linarith)) (by norm_num)) _) _

theorem two_layers {ω : ℂ} (hw : Cube ω) (ha : Angular ω)
    {H G M h : ℝ} (hr : regime H G M) (hh : H ≤ h)
    (D : Fin 3 → Tri) (hD : ∀ j, UnitRow (D j)) :
    ∃ b : ℂ, normSq b = 1 ∧ ∀ s : ℂ, (s=b ∨ s= -b) → ∃ B : Fin 3 → Tri,
      (∀ j, Flip (B j) (D j)) ∧ ∀ (p q : ℂ) (r : Tri), Pay h M s p ≤
        ∑ j, ∑ l, gain (1/(1+h)) (B j l)
          (obs (obs p q (rot ω j)) (r j) (rot ω l)) := by
  obtain ⟨B,A,c,hB,hx,hc,hc'⟩ := ha hr hh D hD
  have hc₁ : 1 ≤ c := (cost_ge (hB 0).2.1).trans (hB 0).2.2.1
  have hc₂ : 1 ≤ cost ω A := cost_ge hx
  have hcG : c ≤ G := (le_mul_of_one_le_right (zero_le_one.trans hc₁) hc₂).trans hc'
  obtain ⟨hH,hM,hm,h₁,h₂⟩ := hr.bounds
  obtain ⟨K,hK,hcK,hcL⟩ := split_factor hr hh hc₁ hc₂ hc'
  have k₀ : 0 < K := zero_lt_one.trans_le hK.1
  have m₀ : 0 < M := zero_lt_one.trans_le hM
  have h₀ := hH.trans_le hh
  have L₀ := (one_le_div k₀).mpr hK.2
  have hlow := (one_lt_div (by positivity : 0 < M^2)).mpr hm
  have hhigh : H/M^2 ≤ h/K^2 := by
    have hH₀ : 0 < H := by linarith
    have hKM := hK.2
    gcongr
  have local_step (j : Fin 3) : normSq (A j) = 1 ∧
      ∀ p q : ℂ, Pay h K (A j) p ≤
        ∑ l, gain (1/(1+h)) (B j l) (obs p q (rot ω l)) := by
    obtain ⟨hBj,hxj,hcj,hnj,hej⟩ := hB j
    obtain ⟨u,hu,he,hh'⟩ := transfer hw (hBj.unit (hD j)) h₀ hK.1 hxj
      (hcj.trans hcG) (h₁.trans_le (thresh_mono hH hh)) (hcj.trans_eq hcK)
    have hnz : (‖angle ω h (B j)‖ : ℂ) ≠ 0 := by
      exact_mod_cast norm_ne_zero_iff.mpr hnj
    rw [show A j = u from mul_left_cancel₀ hnz (hej.symm.trans he)]
    exact ⟨hu,hh'⟩
  have hA : UnitRow A := fun j => (local_step j).1
  obtain ⟨b,hb,_,hu⟩ := transfer hw hA (hlow.trans_le hhigh) L₀ hx hc
    (by rw [show ((2:ℝ)-1)/2 = 1/2 by norm_num]; exact h₂.trans_le (thresh_mono hlow hhigh)) hcL
  have hsum (p q : ℂ) (r : Tri) : Pay h M b p ≤
      ∑ j, ∑ l, gain (1/(1+h)) (B j l) (obs (obs p q (rot ω j)) (r j) (rot ω l)) := by
    have Hmain := mul_le_mul_of_nonneg_left (hu p q) (rate_pos h₀ hK.1).le
    rw [pay_mul h₀ hK.1 L₀,mul_div_cancel₀ _ k₀.ne',Finset.mul_sum] at Hmain
    apply Hmain.trans
    apply Finset.sum_le_sum
    intro j _
    rw [← pay_as_gain h₀ hK.1]
    exact (local_step j).2 _ (r j)
  refine ⟨b,hb,?_⟩
  rintro s (rfl | rfl)
  · exact ⟨B,fun j => (hB j).1,hsum⟩
  · refine ⟨fun j l => -B j l,fun j => (hB j).1.neg,fun p q r => ?_⟩
    simpa only [pay_rotate,obs_rotate,gain_rotate] using hsum (I*p) (I*q) (fun j => I*r j)


structure Stage where
  I : Type
  fI : Fintype I
  P : Type
  eval : P → I → ℂ

attribute [instance] Stage.fI

def base : Stage := ⟨Bool,inferInstance,ℂ,fun p _ => p⟩

def layer (ω : ℂ) (S : Stage) : Stage :=
  ⟨S.I × Fin 3,inferInstance,S.P × (S.I → ℂ),
      fun x ij => obs (S.eval x.1 ij.1) (x.2 ij.1) (rot ω ij.2)⟩

def tower (ω : ℂ) : ℕ → Stage
  | 0 => base
  | k+1 => layer ω (tower ω k)

def Selected (S : Stage) (h : ℝ) : Prop :=
  ∀ D : S.I → ℂ, UnitRow D → ∃ B : S.I → ℂ, Flip B D ∧
    ∀ p : S.P, 0 ≤ ∑ i, gain (1/(1+h)) (B i) (S.eval p i)

lemma base_pair {d e : ℂ} (hd : normSq d = 1) (he : normSq e = 1)
    (hs : (d*conj e).re ≤ 0) (p : ℂ) :
    0 ≤ gain (1/(1+6)) d p + gain (1/(1+6)) e p := by
  have h : ‖d+e‖^2 ≤ 2 := by
    rw [Complex.sq_norm,normSq_add,hd,he]
    linarith
  have h' : ‖d+e‖ ≤ 10/7 := by nlinarith
  have hn := (abs_le.mp (abs_re_le_norm ((d+e)*p^2))).1
  rw [norm_mul,norm_pow,Complex.sq_norm,add_mul,add_re] at hn
  unfold gain axial
  linarith only [hn,mul_le_mul_of_nonneg_right h' (normSq_nonneg p)]

theorem selected_base : Selected base 6 := by
  change ∀ D : Bool → ℂ, UnitRow D → ∃ B : Bool → ℂ, Flip B D ∧
    ∀ p : ℂ, 0 ≤ ∑ i, gain (1/(1+6)) (B i) p
  intro D hD
  rcases le_total (D true * conj (D false)).re 0 with h|h
  · refine ⟨D,fun _ => Or.inl rfl,fun p => ?_⟩
    rw [Fintype.sum_bool]
    exact base_pair (hD _) (hD _) h p
  · refine ⟨fun i => if i then -D i else D i,?_,fun p => ?_⟩
    · intro i
      cases i <;> simp
    · rw [Fintype.sum_bool]
      apply base_pair (d := -D true) (e := D false) _ (hD false)
      · rw [neg_mul,neg_re]; exact neg_nonpos.mpr h
      · simp [hD true]

lemma sum_rule {g h K : ℝ} (hg : 0 ≤ g) (hh : 1 < h) (hk : 1 ≤ K)
    (hc : g*K^2 ≤ h) {S : Stage} {B : S.I → ℂ}
    (sel : ∀ p : S.P, 0 ≤ ∑ i, gain (1/(1+g)) (B i) (S.eval p i)) (p : S.P) :
    0 ≤ ∑ i, Pay h K (B i) (S.eval p i) := by
  have kp : 0 < K := zero_lt_one.trans_le hk
  have hgh := (le_div_iff₀ (sq_pos_of_pos kp)).mpr hc
  simp only [pay_as_gain hh hk,← Finset.mul_sum]
  exact mul_nonneg (rate_pos hh hk).le ((sel p).trans
    (Finset.sum_le_sum (fun _ _ => gain_mono hg hgh _ _)))

theorem selected_one {ω : ℂ} (hw : Cube ω) : Selected (layer ω base) 31 := by
  change ∀ D : base.I × Fin 3 → ℂ, UnitRow D → ∃ B : base.I × Fin 3 → ℂ, Flip B D ∧
    ∀ p : base.P × (base.I → ℂ), 0 ≤ ∑ ij, gain (1/(1+31)) (B ij)
      (obs (base.eval p.1 ij.1) (p.2 ij.1) (rot ω ij.2))
  intro D hD
  choose b hb hs using fun i => one_layer hw (fun j => D (i,j)) (fun j => hD (i,j))
  obtain ⟨s,hsb,hsel⟩ := selected_base b hb
  choose B hB hsum using fun i => hs i (s i) (hsb i)
  refine ⟨fun ij => B ij.1 ij.2,fun ij => hB ij.1 ij.2,fun p => ?_⟩
  rw [Fintype.sum_prod_type]
  apply (sum_rule (S:=base) (by norm_num : (0:ℝ) ≤ 6) (by norm_num : (1:ℝ) < 31)
    (by norm_num : (1:ℝ) ≤ 226/100) (by norm_num) hsel p.1).trans
  exact Finset.sum_le_sum (fun i _ => hsum i _ (p.2 i))

theorem selected_pair {ω : ℂ} (hw : Cube ω) (ha : Angular ω) {S : Stage}
    {g h H G M : ℝ} (hr : regime H G M) (hh : H ≤ h) (hg : 0 ≤ g)
    (hc : g*M^2 ≤ h) (hsel : Selected S g) :
    Selected (layer ω (layer ω S)) h := by
  change ∀ D : (S.I × Fin 3) × Fin 3 → ℂ, UnitRow D →
    ∃ B : (S.I × Fin 3) × Fin 3 → ℂ, Flip B D ∧
      ∀ p : (S.P × (S.I → ℂ)) × (S.I × Fin 3 → ℂ), 0 ≤ ∑ ijl, gain (1/(1+h)) (B ijl)
        (obs (obs (S.eval p.1.1 ijl.1.1) (p.1.2 ijl.1.1) (rot ω ijl.1.2))
          (p.2 ijl.1) (rot ω ijl.2))
  intro D hD
  choose b hb hs using fun i => two_layers hw ha hr hh
    (fun j l => D ((i,j),l)) (fun j l => hD ((i,j),l))
  obtain ⟨s,hsb,hsel⟩ := hsel b hb
  choose B hB hsum using fun i => hs i (s i) (hsb i)
  refine ⟨fun ijl => B ijl.1.1 ijl.1.2 ijl.2,fun ijl => hB ijl.1.1 ijl.1.2 ijl.2,fun p => ?_⟩
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  apply (sum_rule (S:=S) hg (hr.bounds.1.trans_le hh) hr.bounds.2.1 hc hsel p.1.1).trans
  exact Finset.sum_le_sum (fun i _ => hsum i _ (p.1.2 i) (fun j => p.2 (i,j)))

lemma odds_nonneg (k : ℕ) : 0 ≤ odds k := by
  rcases k with _|_|_|_|k <;> rw [odds] <;> positivity

theorem selected_all {ω : ℂ} (hw : Cube ω) (ha : Angular ω) :
    ∀ k : ℕ, Selected (tower ω k) (odds k)
  | 0 => selected_base
  | 1 => selected_one hw
  | k+2 => by
    obtain ⟨H,G,M,hr,hh,hc⟩ := depth_step k
    exact selected_pair hw ha hr hh (odds_nonneg k) hc (selected_all hw ha k)


def component (pick : Bool) (p : ℂ) : ℝ := if pick then p.re else p.im

lemma component_id {u : ℂ} (hu : normSq u = 1) (b : ℂ)
    (hb : b = u^2 ∨ b = -(u^2)) : ∃ pick : Bool, ∀ p : ℂ,
    axial b p = (component pick (u*p))^2 := by
  have aux (p : ℂ) : normSq p = normSq (u*p) := by rw [normSq_mul,hu,one_mul]
  rcases hb with rfl | rfl
  · refine ⟨true,fun p => ?_⟩
    rw [axial,aux p,← mul_pow,normSq_apply,pow_two,mul_re (u*p) (u*p)]
    simp only [component,ite_true]
    ring
  · refine ⟨false,fun p => ?_⟩
    rw [axial,aux p,neg_mul,neg_re,← mul_pow,normSq_apply,pow_two,mul_re (u*p) (u*p)]
    simp only [component,Bool.false_eq_true,ite_false]
    ring

def ComponentBound (S : Stage) (C : ℝ) : Prop :=
  ∀ D : S.I → ℂ, UnitRow D → ∃ b : S.I → Bool, ∀ p : S.P,
    ∑ i, normSq (D i * S.eval p i) ≤ C * ∑ i, (component (b i) (D i*S.eval p i))^2

lemma Selected.bound {S : Stage} {h C : ℝ} (hs : Selected S h) (hh : 0 ≤ h)
    (hc : 1+h ≤ C) : ComponentBound S C := by
  intro D hD
  obtain ⟨B,hB,hu⟩ := hs (fun i => D i ^ 2) (fun i => by simp [map_pow,hD i])
  choose b hb using fun i => component_id (hD i) (B i) (hB i)
  refine ⟨b,fun p => ?_⟩
  have hp := hu p
  simp only [gain,hb,Finset.sum_sub_distrib,← Finset.mul_sum] at hp
  unfold UnitRow at hD
  simp only [normSq_mul,hD,one_mul]
  have he := sub_nonneg.mp hp
  rw [one_div,← div_eq_inv_mul] at he
  rw [mul_comm C]
  exact ((div_le_iff₀ (by positivity)).mp he).trans
    (mul_le_mul_of_nonneg_left hc (Finset.sum_nonneg fun _ _ => sq_nonneg _))

lemma size (ω : ℂ) (k : ℕ) : Fintype.card (tower ω k).I = 2*3^k := by
  induction k with
  | zero =>
    change Fintype.card Bool = 2*3^0
    simp
  | succ k ih =>
    change Fintype.card ((tower ω k).I × Fin 3) = 2*3^(k+1)
    simp [Fintype.card_prod,ih,pow_succ,mul_assoc]

/-- Conditional on the scalar nine-phase sign choice, a single real row
per complex component suffices for the prescribed eventual GTZ bound. -/
theorem depth_41 {ω : ℂ} (hw : Cube ω) (ha : Angular ω) {k : ℕ} (hk : 41 ≤ k) :
    ComponentBound (tower ω k) (2*(Fintype.card (tower ω k).I : ℝ)) := by
  apply (selected_all hw ha k).bound (odds_nonneg k)
  rw [size]
  push_cast
  linarith only [eventual_depth hk]

theorem phase_bound {ω : ℂ} (hw : Cube ω) (ha : Angular ω) (k : ℕ) :
    ComponentBound (tower ω k) (1+12*(73/25)^k) := by
  exact (selected_all hw ha k).bound (odds_nonneg k) (by linarith only [odds_le k])

#print axioms selected_one
#print axioms selected_all
#print axioms phase_bound
#print axioms depth_41
end RA18.RecTwo
