module
public import RA18.Uniform
@[expose] public section

/-! Iteration with a different real block at each level. -/
open Matrix Finset Module Filter Topology
noncomputable section
namespace RA18

def canSample {ι : Type} [Fintype ι] (X : Set (ι → ℝ)) (r : ℕ) (b : ℝ) :=
  ∃ I : Finset ι, I.card ≤ r ∧ ∀ p ∈ X, energy p ≤ b * ∑ i ∈ I, (p i)^2

def children {ι κ : Type} {q : ℕ} (X : Set (ι → ℝ)) (B : Frame κ q) (a : κ → ℝ) :
    Set (ι × κ → ℝ) :=
  {z | ∃ p ∈ X, ∃ y : ι → Fin q → ℝ, z = Function.uncurry (lifted B a p y)}

/-- Each layer uses an arbitrary real scalar-input block with 2 to M rows.
The layer dimensions and coefficients may change freely with depth. -/
inductive Tower (M : ℕ) (b : ℝ) :
    (k r : ℕ) → {ι : Type} → [Fintype ι] → Set (ι → ℝ) → Prop where
  | base {ι : Type} [Fintype ι] {X : Set (ι → ℝ)} {r : ℕ}
      (hn : 1 ≤ Fintype.card ι) (s : canSample X r (b * Fintype.card ι)) :
      Tower M b 0 r X
  | layer {ι κ : Type} [Fintype ι] [Fintype κ] {X : Set (ι → ℝ)} {k r q : ℕ}
      (h : Tower M b k r X) (B : Frame κ q) (a : κ → ℝ) (ho : ortho B)
      (ha : a ≠ 0) (hab : Bᵀ *ᵥ a = 0) (lo : 2 ≤ Fintype.card κ) (hi : Fintype.card κ ≤ M) :
      Tower M b (k+1) (Fintype.card ι * q + r) (children X B a)

variable {M k r : ℕ} {b t : ℝ} {ι κ : Type} [Fintype ι] [Fintype κ] {X : Set (ι → ℝ)}

lemma canSample.mono {a b : ℝ} (h : canSample X r a) (hab : a ≤ b) : canSample X r b := by
  obtain ⟨s,hs,h⟩ := h
  exact ⟨s,hs,fun p hp => (h _ hp).trans
    (mul_le_mul_of_nonneg_right hab (sum_nonneg fun _ _ => sq_nonneg _))⟩

lemma canSample.layer {q : ℕ} (s : canSample X r b) (hb : 0 < b)
    (B : Frame κ q) (a : κ → ℝ) (ho : ortho B)
    (ha : a ≠ 0) (hab : Bᵀ *ᵥ a = 0) (hm : Fintype.card κ ≤ M)
    {e : ℝ} (he : 0 < e) (he' : e ≤ 1) :
    canSample (children X B a) (Fintype.card ι * q + r)
      ((1+2*e)*(Fintype.card κ:ℝ)*b+toll M/e^(2*M)) := by
  classical
  obtain ⟨I,hI,hs⟩ := s
  obtain ⟨J,hJ,h⟩ := uniform_real_block B a ho ha hab hm he he' I
  refine ⟨univ.biUnion (fun i => (J i).image fun j => (i,j)),?_,?_⟩
  · exact card_biUnion_le.trans ((sum_le_sum (fun _ _ => card_image_le)).trans
      (hJ.trans (by omega)))
  rintro _ ⟨p,hp,y,rfl⟩
  have disj : (↑(univ : Finset ι) : Set ι).PairwiseDisjoint
      (fun i => (J i).image fun j => (i,j)) := by
    intro i _ k _ hne
    apply disjoint_left.mpr
    intro z hz hz'
    obtain ⟨j,_,rfl⟩ := mem_image.mp hz
    obtain ⟨l,_,heq⟩ := mem_image.mp hz'
    exact hne (congrArg Prod.fst heq.symm)
  rw [sum_biUnion disj]
  simp only [sum_image (fun _ _ _ _ h => (Prod.mk.inj h).2),
    energy,Fintype.sum_prod_type,Function.uncurry_apply_pair]
  exact h b hb p (hs _ hp) y

lemma schedule (M : ℕ) : ∃ t : ℝ, 0 < t ∧ t < 1 ∧ 1 ≤ 2*t^(2*M+1) := by
  have h : Continuous (fun t : ℝ => 2*t^(2*M+1)) := by fun_prop
  have h1 : ∀ᶠ t : ℝ in 𝓝[<] 1, 1 < 2*t^(2*M+1) :=
    (h.continuousAt.eventually (lt_mem_nhds (by norm_num))).filter_mono nhdsWithin_le_nhds
  have h2 : ∀ᶠ t : ℝ in 𝓝[<] 1, 0 < t :=
    (lt_mem_nhds (by norm_num : (0:ℝ) < 1)).filter_mono nhdsWithin_le_nhds
  obtain ⟨t,ht,hp,hl⟩ := (h1.and (h2.and self_mem_nhdsWithin)).exists
  exact ⟨t,hp,hl,ht.le⟩

def cap (M : ℕ) (b t : ℝ) (k : ℕ) :=
  (b+toll M)*Real.exp (3*(1-t^k)/(1-t))

lemma toll_pos (M : ℕ) : 0 < toll M := by unfold toll; positivity

lemma cap_lo (M : ℕ) (hb : 0 < b) (ht : 0 < t) (ht' : t < 1) (k : ℕ) :
    toll M ≤ cap M b t k := by
  have h := toll_pos M
  have h1 : 1 ≤ Real.exp (3*(1-t^k)/(1-t)) := by
    rw [Real.one_le_exp_iff]
    exact div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr (pow_le_one₀ ht.le ht'.le)))
      (by linarith)
  exact le_trans (le_add_of_nonneg_left hb.le) (le_mul_of_one_le_right (by positivity) h1)

lemma cap_hi (M : ℕ) (hb : 0 < b) (ht : 0 < t) (ht' : t < 1) (k : ℕ) :
    cap M b t k ≤ (b+toll M)*Real.exp (3/(1-t)) := by
  have h := toll_pos M
  unfold cap
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Real.exp_le_exp]
  exact div_le_div_of_nonneg_right (by linarith [pow_pos ht k]) (by linarith)

lemma cap_step {n m : ℝ} (hb : 0 < b) (ht : 0 < t) (ht' : t < 1)
    (hs : 1 ≤ 2*t^(2*M+1)) (hn : 2^k ≤ n) (hm : 2 ≤ m) :
    (1+2*t^k)*m*(cap M b t k*n) + toll M/(t^k)^(2*M) ≤ cap M b t (k+1)*(n*m) := by
  have hC := cap_lo M hb ht ht' k
  have hP := toll_pos M
  have hcp := hP.trans_le hC
  have hnp := (by positivity : 0 < (2:ℝ)^k).trans_le hn
  have hmp : 0 < m := by linarith
  have he : 1 ≤ (n*m)*(t^k*(t^k)^(2*M)) := by
    have h := one_le_pow₀ hs (n := k)
    rw [mul_pow,pow_succ,mul_pow,← pow_mul,mul_comm (2*M),pow_mul,mul_comm _ (t^k)] at h
    exact h.trans (mul_le_mul_of_nonneg_right
      (hn.trans (le_mul_of_one_le_right hnp.le (by linarith))) (by positivity))
  have hcost : toll M/(t^k)^(2*M) ≤ cap M b t k * (n*m) * t^k := by
    apply (div_le_iff₀ (by positivity)).mpr
    exact hC.trans (by linarith only [mul_le_mul_of_nonneg_left he hcp.le])
  have hstep : cap M b t k*(1+3*t^k) ≤ cap M b t (k+1) := by
    apply le_trans (mul_le_mul_of_nonneg_left (show 1+3*t^k ≤ Real.exp (3*t^k)
      from by rw [add_comm]; exact Real.add_one_le_exp _) hcp.le)
    unfold cap
    rw [mul_assoc,← Real.exp_add,pow_succ]
    exact le_of_eq (by congr 2; field_simp; ring)
  linarith only [mul_le_mul_of_nonneg_right hstep (mul_nonneg hnp.le hmp.le),hcost]



lemma Tower.estimate (h : Tower M b k r X) (hb : 0 < b)
    (ht : 0 < t) (ht' : t < 1) (hs : 1 ≤ 2*t^(2*M+1)) :
    2^k ≤ (Fintype.card ι:ℝ) ∧ canSample X r (cap M b t k * Fintype.card ι) := by
  induction h with
  | base hn s =>
    have h0 : 0 ≤ toll M := (toll_pos M).le
    exact ⟨by simp; exact_mod_cast hn,s.mono (mul_le_mul_of_nonneg_right
      (by simpa [cap] using (show b ≤ b+toll M by linarith)) (by positivity))⟩
  | @layer ι κ _ _ X k r q h B a ho ha hab lo hi ih =>
    have hn := ih.1
    have hm : 2 ≤ (Fintype.card κ:ℝ) := by exact_mod_cast lo
    rw [Fintype.card_prod,Nat.cast_mul]
    refine ⟨?_,?_⟩
    · rw [pow_succ]
      exact mul_le_mul hn hm (by norm_num) (by positivity)
    have hh : 0 < cap M b t k := (toll_pos _).trans_le (cap_lo _ hb ht ht' k)
    have hc : 0 < (Fintype.card ι:ℝ) := lt_of_lt_of_le (by positivity) hn
    exact (ih.2.layer (by positivity) B a ho ha hab hi (pow_pos ht k)
      (pow_le_one₀ ht.le ht'.le)).mono (cap_step hb ht ht' hs hn hm)

/-- A single constant for every depth, set of dimensions and sequence of
real blocks with bounded row counts. No lower singular bound on submatrices
of the blocks is assumed. -/
theorem tower_bound (M : ℕ) (b : ℝ) (hb : 0 < b) :
    ∃ C : ℝ, 0 < C ∧ ∀ (k r : ℕ) {ι : Type} [Fintype ι] (X : Set (ι → ℝ)),
      Tower M b k r X → canSample X r (C * Fintype.card ι) := by
  obtain ⟨t,ht,ht',hs⟩ := schedule M
  have hp := toll_pos M
  refine ⟨(b+toll M)*Real.exp (3/(1-t)),by positivity,?_⟩
  intro k r ι _ X h
  exact (h.estimate hb ht ht' hs).2.mono
    (mul_le_mul_of_nonneg_right (cap_hi M hb ht ht' k) (by positivity))

end RA18
