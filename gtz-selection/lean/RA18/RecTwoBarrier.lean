module
public import RA18.RecTwoPairs
@[expose] public section

/-! Why selecting complete complex rows ceases to suffice at depth three. -/
open Complex
open scoped ComplexConjugate
noncomputable section
namespace RA18.RecTwo
set_option maxHeartbeats 1200000
set_option linter.style.longLine false

def single (δ : ℝ) := -(δ*(2-3*δ)/(1-3*δ))
def double (δ : ℝ) := (1-δ)*(1-3*δ)/(2-3*δ)
def pull (δ : ℝ) := δ*(2-3*δ)^2/(1-3*δ+3*δ^2)

lemma weights {δ : ℝ} (hd : δ ≤ 1/7) :
    0 < double δ-single δ ∧ single δ = -(double δ-single δ)*pull δ := by
  have h1 : 0 < 1-3*δ := by linarith
  have h2 : 0 < 2-3*δ := by linarith
  have h3 : 0 < 1-3*δ+3*δ^2 := by positivity
  have h : double δ - single δ = (1-3*δ+3*δ^2)/((1-3*δ)*(2-3*δ)) := by
    unfold double single
    field_simp
    ring
  rw [h]
  refine ⟨by positivity,?_⟩
  unfold single pull
  rw [neg_mul,neg_inj,div_mul_div_comm,div_eq_div_iff h1.ne' (by positivity)]
  ring

lemma single_min {δ : ℝ} (hd : δ ≤ 1/7) (p : ℂ) :
    ∃ r : ℂ, normSq (p+r)/3-δ*(normSq p+normSq r) = single δ*normSq p := by
  have h1 : 0 < 1-3*δ := by linarith
  refine ⟨((-1/(1-3*δ):ℝ):ℂ)*p,?_⟩
  rw [show p+((-1/(1-3*δ):ℝ):ℂ)*p=(((1+ -1/(1-3*δ)):ℝ):ℂ)*p by
      rw [ofReal_add,ofReal_one,add_mul,one_mul],
    normSq_mul,normSq_mul,normSq_ofReal,normSq_ofReal,single]
  field_simp
  ring

lemma double_min {δ : ℝ} (hd : δ ≤ 1/7) (p : ℂ) :
    ∃ r : ℂ, (normSq p+normSq r)-normSq (p+r)/3-δ*(normSq p+normSq r) = double δ*normSq p := by
  have h2 : 0 < 2-3*δ := by linarith
  refine ⟨((1/(2-3*δ):ℝ):ℂ)*p,?_⟩
  rw [show p+((1/(2-3*δ):ℝ):ℂ)*p=(((1+1/(2-3*δ)):ℝ):ℂ)*p by
      rw [ofReal_add,ofReal_one,add_mul,one_mul],
    normSq_mul,normSq_mul,normSq_ofReal,normSq_ofReal,double]
  field_simp
  ring

lemma obs_min {δ : ℝ} (hd : δ ≤ 1/7) (p t : ℂ) (hu : normSq t = 1) :
    (∃ q : ℂ, normSq (obs p q t)-δ*(normSq p+normSq q) = single δ*normSq p) ∧
    (∃ q : ℂ, normSq p+normSq q-normSq (obs p q t)-δ*(normSq p+normSq q) =
       double δ*normSq p) := by
  have h (r : ℂ) : t*(conj t*r)=r ∧ normSq (conj t*r)=normSq r := by
    simp [← mul_assoc,mul_conj,hu,normSq_mul]
  constructor
  · obtain ⟨r,hr⟩ := single_min hd p
    exact ⟨conj t*r,by rw [obs_square,(h r).1,(h r).2]; exact hr⟩
  · obtain ⟨r,hr⟩ := double_min hd p
    exact ⟨conj t*r,by rw [obs_square,(h r).1,(h r).2]; exact hr⟩

abbrev Picks := Fin 3 → Bool
def tally (b : Picks) : ℕ := ∑ i, mass (b i)
def on (b : Picks) : Bool := decide (2 ≤ tally b)
def samples (ω : ℂ) (b : Picks) (p q : ℂ) :=
  ∑ j, retained (b j) (obs p q (rot ω j))

lemma per_row {ω : ℂ} (hw : Cube ω) {δ : ℝ} (hd : δ ≤ 1/7)
    (b : Picks) (p : ℂ) (hb : 1 ≤ tally b) (ht : 3 ≤ tally b → p=0) :
    ∃ q : ℂ, samples ω b p q - δ*(normSq p+normSq q) =
      (double δ-single δ)*(retained (on b) p - pull δ*normSq p) := by
  have s : (double δ-single δ)*(0-pull δ*normSq p)=single δ*normSq p := by
    linear_combination -normSq p*(weights hd).2
  have t : (double δ-single δ)*(normSq p-pull δ*normSq p)=double δ*normSq p := by
    linear_combination -normSq p*(weights hd).2
  simp only [zero_sub,mul_neg] at s
  obtain ⟨⟨q0,h0⟩,⟨q0',h0'⟩⟩ := obs_min hd p 1 (by simp)
  obtain ⟨⟨q1,h1⟩,⟨q1',h1'⟩⟩ := obs_min hd p ω hw.unit
  obtain ⟨⟨q2,h2⟩,⟨q2',h2'⟩⟩ := obs_min hd p (ω^2) (by simp [map_pow,hw.unit])
  unfold samples on tally at *
  rw [Fin.sum_univ_three] at hb ht
  simp only [Fin.sum_univ_three]
  cases a : b 0 <;> cases c : b 1 <;> cases d : b 2 <;>
    simp [a,c,d,mass,retained,rot] at hb ht ⊢
  · exact ⟨q2,h2.trans s.symm⟩
  · exact ⟨q1,h1.trans s.symm⟩
  · refine ⟨q0',?_⟩
    rw [t]
    linarith only [h0',obs_total hw p q0']
  · exact ⟨q0,h0.trans s.symm⟩
  · refine ⟨q1',?_⟩
    rw [t]
    linarith only [h1',obs_total hw p q1']
  · refine ⟨q2',?_⟩
    rw [t]
    linarith only [h2',obs_total hw p q2']
  · exact ⟨0, by simp [ht,obs]⟩


def lower (k : ℕ) : ℝ := 19/10*4^k+1/12

lemma lower_pos (k : ℕ) : 0 < lower k := by unfold lower; positivity

lemma pull_bound (k : ℕ) :
    1/lower (k+1) ≤ 1/7 ∧ 1/lower k ≤ pull (1/lower (k+1)) := by
  have l := lower_pos k
  have u := lower_pos (k+1)
  have e : lower (k+1) = 4*lower k - 1/4 := by unfold lower; rw [pow_succ]; ring
  have h : 1/lower (k+1) ≤ 1/7 := by
    apply one_div_le_one_div_of_le (by norm_num)
    unfold lower
    rw [pow_succ]
    linarith only [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 4) (n:=k)]
  refine ⟨h,?_⟩
  let d := 1/lower (k+1)
  change 1/lower k ≤ pull d
  change d ≤ 1/7 at h
  have hd : 0 < d := by unfold d; positivity
  have he : (4*lower k-1/4)*d=1 := by rw [← e]; unfold d; field_simp
  have h1 : 0 < 1-3*d := by linarith
  have h3 : 0 < 1-3*d+3*d^2 := by positivity
  rw [pull,div_le_div_iff₀ l h3]
  have h4 : 0 < (2-3*d)^2-12*d := by nlinarith [sq_nonneg d]
  linarith only [mul_pos h4 hd,congrArg (fun y : ℝ => y*(2-3*d)^2) he]

def Weak (S : Stage) (δ : ℝ) : Prop :=
  ∀ b : S.I → Bool, 2*(∑ i, mass (b i)) ≤ Fintype.card S.I →
    ∃ p : S.P, 0 < (∑ i, normSq (S.eval p i)) ∧
      (∑ i, retained (b i) (S.eval p i)) < δ * ∑ i, normSq (S.eval p i) ∧
      (2*(∑ i, mass (b i)) < Fintype.card S.I → (∑ i, retained (b i) (S.eval p i)) = 0)

lemma weak_base : Weak base (1/lower 0) := by
  change ∀ b : Bool → Bool, 2*(∑ i, mass (b i)) ≤ Fintype.card Bool →
    ∃ p : ℂ, 0 < (∑ _i : Bool, normSq p) ∧
      (∑ i, retained (b i) p) < 1/lower 0 * ∑ _i : Bool, normSq p ∧
      (2*(∑ i, mass (b i)) < Fintype.card Bool → (∑ i, retained (b i) p) = 0)
  intro b hb
  refine ⟨1,?_⟩
  simp only [Fintype.sum_bool] at hb ⊢
  cases a : b true <;> cases c : b false <;> simp_all [mass,retained,lower] <;> norm_num

lemma zero_parent (ω : ℂ) (k : ℕ) : ∃ p : (tower ω k).P, ∀ i, (tower ω k).eval p i = 0 := by
  induction k with
  | zero => exact ⟨(0:ℂ),fun _ => rfl⟩
  | succ k ih =>
    obtain ⟨p,hp⟩ := ih
    change ∃ x : (tower ω k).P × ((tower ω k).I → ℂ),
      ∀ ij : (tower ω k).I × Fin 3, obs ((tower ω k).eval x.1 ij.1) (x.2 ij.1) (rot ω ij.2) = 0
    exact ⟨(p,fun _ => 0),fun ij => by simp [obs,hp]⟩

lemma sel_nonneg (b : Bool) (p : ℂ) : 0 ≤ retained b p := by
  unfold retained
  split
  · exact normSq_nonneg _
  · exact le_rfl

lemma tally_bounds {b : Picks} (h : 1 ≤ tally b) :
    1+mass (on b) ≤ tally b ∧ (3 ≤ tally b → 1+mass (on b) < tally b) := by
  simp only [mass,on,decide_eq_true_eq]
  split <;> omega

lemma counted {ι : Type} [Fintype ι] (D : ι → Picks) (hd : ∀ i, 1 ≤ tally (D i))
    (hc : 2*(∑ i, tally (D i)) ≤ Fintype.card ι * 3) :
    2*(∑ i, mass (on (D i))) ≤ Fintype.card ι ∧
    ((2*(∑ i, tally (D i)) < Fintype.card ι * 3 ∨ ∃ i, 3 ≤ tally (D i)) →
      2*(∑ i, mass (on (D i))) < Fintype.card ι) := by
  have h (i : ι) := tally_bounds (hd i)
  have hs := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => (h i).1)
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one] at hs
  refine ⟨by omega,?_⟩
  rintro (h'|⟨i,hi⟩)
  · omega
  · have hs' := Finset.sum_lt_sum (s:=Finset.univ) (fun i _ => (h i).1)
      ⟨i,Finset.mem_univ _,(h i).2 hi⟩
    simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one] at hs'
    omega

lemma row_sum {ω : ℂ} (hw : Cube ω) {ι : Type} [Fintype ι] {δ : ℝ} (hd : δ ≤ 1/7)
    (D : ι → Picks) (p : ι → ℂ) (hb : ∀ i, 1 ≤ tally (D i))
    (ht : ∀ i, 3 ≤ tally (D i) → p i=0) :
    ∃ q : ι → ℂ, (∑ i, samples ω (D i) (p i) (q i)) -
      δ*(∑ i, (normSq (p i)+normSq (q i))) =
      (double δ-single δ)*((∑ i, retained (on (D i)) (p i)) - pull δ*(∑ i, normSq (p i))) := by
  choose q hq using fun i => per_row hw hd (D i) (p i) (hb i) (ht i)
  refine ⟨q,?_⟩
  simp only [Finset.mul_sum,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun i _ => hq i)


lemma zero_missing {ω : ℂ} {ι : Type} [Fintype ι] (D : ι → Picks)
    (ht : ¬∀ i, 1 ≤ tally (D i)) :
    ∃ q : ι → ℂ, 0 < (∑ i, normSq (q i)) ∧ (∑ i, samples ω (D i) 0 (q i)) = 0 := by
  classical
  push Not at ht
  obtain ⟨i,hi⟩ := ht
  have hm (j : Fin 3) : D i j = false := by
    have h : mass (D i j) ≤ tally (D i) :=
      Finset.single_le_sum (f:=fun j => mass (D i j)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    cases hq : D i j
    · rfl
    · simp [hq,mass] at h
      omega
  refine ⟨fun k => if k=i then 1 else 0,?_,?_⟩
  · exact Finset.sum_pos' (fun k _ => normSq_nonneg _) ⟨i,Finset.mem_univ _,by simp⟩
  · refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : k=i
    · subst k
      simp [samples,hm,retained]
    · simp [samples,hk,retained,obs]

lemma weak_step {ω : ℂ} (hw : Cube ω) {S : Stage} {k : ℕ}
    (hz : ∃ p : S.P, ∀ i, S.eval p i = 0) (hs : Weak S (1/lower k)) :
    Weak (layer ω S) (1/lower (k+1)) := by
  have hδ : 0 < 1/lower (k+1) := one_div_pos.mpr (lower_pos _)
  obtain ⟨h1,h2⟩ := pull_bound k
  change ∀ b : S.I × Fin 3 → Bool, 2*(∑ ij, mass (b ij)) ≤ Fintype.card (S.I × Fin 3) →
    ∃ p : S.P × (S.I → ℂ),
      0 < (∑ ij : S.I × Fin 3, normSq (obs (S.eval p.1 ij.1) (p.2 ij.1) (rot ω ij.2))) ∧
      (∑ ij, retained (b ij) (obs (S.eval p.1 ij.1) (p.2 ij.1) (rot ω ij.2))) <
      1/lower (k+1) * (∑ ij : S.I × Fin 3, normSq (obs (S.eval p.1 ij.1) (p.2 ij.1) (rot ω ij.2))) ∧
      (2*(∑ ij, mass (b ij)) < Fintype.card (S.I × Fin 3) →
      (∑ ij, retained (b ij) (obs (S.eval p.1 ij.1) (p.2 ij.1) (rot ω ij.2))) = 0)
  intro b hb
  let D : S.I → Picks := fun i j => b (i,j)
  have energy (p q : ℂ) : (∑ j, normSq (obs p q (rot ω j))) = normSq p + normSq q := by
    rw [Fin.sum_univ_three]
    exact obs_total hw p q
  simp only [Fintype.sum_prod_type,Fintype.card_prod,Fintype.card_fin,energy] at hb ⊢
  change 2 * (∑ i, tally (D i)) ≤ Fintype.card S.I * 3 at hb
  change ∃ x : S.P × (S.I → ℂ), 0 < (∑ i, (normSq (S.eval x.1 i)+normSq (x.2 i))) ∧
    (∑ i, samples ω (D i) (S.eval x.1 i) (x.2 i)) <
      1/lower (k+1) * ∑ i, (normSq (S.eval x.1 i)+normSq (x.2 i)) ∧
    (2*(∑ i, tally (D i)) < Fintype.card S.I * 3 →
      (∑ i, samples ω (D i) (S.eval x.1 i) (x.2 i)) = 0)
  by_cases hD : ∀ i, 1 ≤ tally (D i)
  · obtain ⟨hc,ht⟩ := counted D hD hb
    obtain ⟨p,hp,hu,hw'⟩ := hs (fun i => on (D i)) hc
    have he (q : S.I → ℂ) : 0 < ∑ i, (normSq (S.eval p i)+normSq (q i)) := by
      rw [Finset.sum_add_distrib]
      exact add_pos_of_pos_of_nonneg hp (Finset.sum_nonneg fun _ _ => normSq_nonneg _)
    by_cases hlt : 2*(∑ i, mass (on (D i))) < Fintype.card S.I
    · have hz' := hw' hlt
      have hh (i : S.I) (hi : 3 ≤ tally (D i)) : S.eval p i = 0 := by
        have he' := Finset.single_le_sum (s:=Finset.univ)
          (f:=fun j => retained (on (D j)) (S.eval p j))
          (fun _ _ => sel_nonneg _ _) (Finset.mem_univ i)
        rw [hz'] at he'
        have ho : on (D i) = true := by simp [on,show 2 ≤ tally (D i) by omega]
        rw [ho] at he'
        exact normSq_eq_zero.mp (le_antisymm he' (normSq_nonneg _))
      obtain ⟨q,hq⟩ := row_sum hw (by norm_num : (0:ℝ) ≤ 1/7) D (S.eval p) hD hh
      simp only [hz',pull,zero_mul,zero_div,sub_zero,mul_zero] at hq
      refine ⟨(p,q),he q,?_,fun _ => hq⟩
      dsimp only
      rw [hq]
      exact mul_pos hδ (he q)
    · have hh (i : S.I) (hi : 3 ≤ tally (D i)) : S.eval p i = 0 :=
        (hlt (ht (Or.inr ⟨i,hi⟩))).elim
      obtain ⟨q,hq⟩ := row_sum hw h1 D (S.eval p) hD hh
      refine ⟨(p,q),he q,?_,fun h => (hlt (ht (Or.inl h))).elim⟩
      apply sub_neg.mp
      dsimp only
      rw [hq]
      exact mul_neg_of_pos_of_neg (weights h1).1
        (sub_neg.mpr (hu.trans_le (mul_le_mul_of_nonneg_right h2 hp.le)))
  · obtain ⟨p,hp⟩ := hz
    obtain ⟨q,hq,he⟩ := zero_missing (ω:=ω) D hD
    refine ⟨(p,q),?_⟩
    simpa only [hp,map_zero,zero_add,he,implies_true,and_true] using
      (show 0 < (∑ i, normSq (q i)) ∧ 0 < (1/lower (k+1)) * (∑ i, normSq (q i)) from
        ⟨hq,mul_pos hδ hq⟩)


theorem paired_lower {ω : ℂ} (hw : Cube ω) (k : ℕ) :
    Weak (tower ω k) (1/lower k) := by
  induction k with
  | zero => exact weak_base
  | succ k ih => exact weak_step hw (zero_parent ω k) ih

lemma compare_lower {k : ℕ} (hk : 3 ≤ k) : 4*3^k ≤ lower k := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hk
  unfold lower
  rw [pow_add,pow_add]
  have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3)
    (by norm_num : (3:ℝ) ≤ 4) j
  linarith [pow_pos (by norm_num : (0:ℝ) < 3) j]

theorem paired_fails {ω : ℂ} (hw : Cube ω) {k : ℕ} (hk : 3 ≤ k)
    (D : (tower ω k).I → ℂ) (hD : UnitRow D)
    (b : (tower ω k).I → Bool)
    (hm : 2*(∑ i, mass (b i)) ≤ Fintype.card (tower ω k).I) :
    ∃ p : (tower ω k).P, (2*(Fintype.card (tower ω k).I : ℝ)) *
      (∑ i, retained (b i) (D i * (tower ω k).eval p i)) <
      ∑ i, normSq (D i * (tower ω k).eval p i) := by
  obtain ⟨p,_,hp,_⟩ := paired_lower hw k b hm
  refine ⟨p,?_⟩
  unfold UnitRow at hD
  simp only [retained,normSq_mul,hD,one_mul]
  rw [one_div,← div_eq_inv_mul,lt_div_iff₀ (lower_pos _),mul_comm] at hp
  apply lt_of_le_of_lt _ hp
  apply mul_le_mul_of_nonneg_right
  · rw [size]
    push_cast
    linarith only [compare_lower hk]
  · exact Finset.sum_nonneg fun i _ => sel_nonneg _ _

#print axioms paired_lower
#print axioms paired_fails
end RA18.RecTwo
