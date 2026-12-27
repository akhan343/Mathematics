module
public import RA18.Separation
public import RA18.Lift
@[expose] public section
/-! In every rank range a minimal failure has independent outer products
and lies on a centered ellipsoid on both sides of complementation. -/
open Matrix Finset
noncomputable section
namespace RA18
variable {ι : Type} [Fintype ι] {r k m R : ℕ}

def products (a : Fin r → ℝ) : Sym2 (Fin r) → ℝ :=
  Sym2.lift ⟨fun i j => a i * a j, fun _ _ => mul_comm _ _⟩

lemma rigid_independent {A : Frame ι r} (h : rigid A) :
    LinearIndependent ℝ (fun i => products (A i)) := by
  rw [Fintype.linearIndependent_iff]
  intro f hf i
  have H (x) : ∑ j, f j * ((A *ᵥ x) j)^2 = 0 := by
    have he : ∑ j, f j • (outer (A j),(0 : ℝ)) = 0 := by
      apply Prod.ext
      · ext a b
        have eq := congrFun hf s(a,b)
        simpa [Prod.fst_sum,Finset.sum_apply,outer,products] using eq
      · simp [Prod.snd_sum]
    have eq := congrArg (quadEval x) he
    simpa only [map_sum,map_smul,smul_eq_mul,quadEval_outer,map_zero,mulVec] using eq
  rcases le_total 0 (∑ j, f j) with hn|hn
  · exact congrFun (h f hn (fun x => (H x).le)) i
  · have hz := h (-f) (by simpa using hn) (fun x => by simp [neg_mul,H])
    exact congrFun (neg_eq_zero.mp hz) i

lemma rigid_count {A : Frame ι r} (h : rigid A) :
    Fintype.card ι ≤ (r+1).choose 2 := by
  have hb := (rigid_independent h).fintype_card_le_finrank
  simpa [Module.finrank_pi,Sym2.card] using hb

def window (R m r : ℕ) : Prop := r ≤ R ∨ m ≤ R+r

def badSize (R m : ℕ) : Prop :=
  ∃ (r : ℕ) (ι : Type) (_ : Fintype ι), Fintype.card ι = m ∧ window R m r ∧
    ∃ (A : Frame ι r) (w : ι → ℝ), (∀ i, 0 ≤ w i) ∧ ∑ i, w i ≤ 1 ∧ ¬ Weighted A w

def below (R m : ℕ) : Prop := ∀ l, l < m → ¬badSize R l

lemma deletion (A : Frame ι r) (hm : below R m) (_hc : Fintype.card ι = m)
    (hb : window R m r) (s : Finset ι) (hsm : s.card < m)
    (w : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) (hs : ∑ i ∈ s, w i ≤ 1) : On A s w := by
  apply On.extend
  by_contra h
  apply hm _ hsm
  exact ⟨r,s,inferInstance,Fintype.card_coe s,by unfold window at *; omega,
    _,_,fun i => hw _ i.property,by rw [sum_coe_sort]; exact hs,h⟩

lemma minimal_rigid (A : Frame ι r) (hm : below R m) (hc : Fintype.card ι = m)
    (hb : window R m r) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i ≤ 1)
    (h : ¬ Weighted A w) : rigid A := by
  intro f hn hf
  classical
  by_contra hne
  have hp : ∃ i, 0 < f i := by
    by_contra! hall
    have hneg : ∀ i ∈ univ, f i ≤ 0 := fun i _ => hall _
    exact hne (funext fun i => (sum_eq_zero_iff_of_nonpos hneg).mp
      (le_antisymm (sum_nonpos hneg) hn) i (mem_univ i))
  obtain ⟨i,hi,hmin⟩ := exists_min_image (univ.filter fun i => 0 < f i)
    (fun i => w i / f i) (by simpa [Finset.Nonempty] using hp)
  have hfi := (mem_filter.mp hi).2
  let z := w i / f i
  have hz : 0 ≤ z := div_nonneg (hw _) hfi.le
  let u := fun j => w j - z * f j
  have hui : u i = 0 := sub_eq_zero.mpr (div_mul_cancel₀ (w i) hfi.ne').symm
  have hu (j) (_ : j ∈ univ.erase i) : 0 ≤ u j := by
    apply sub_nonneg.mpr
    rcases le_or_gt (f j) 0 with h|h
    · exact (mul_nonpos_of_nonneg_of_nonpos hz h).trans (hw _)
    exact (le_div_iff₀ h).mp (hmin j (mem_filter.mpr ⟨mem_univ _,h⟩))
  have hsum : ∑ j ∈ univ.erase i, u j ≤ 1 := by
    rw [sum_erase_eq_sub (mem_univ i),hui,sub_zero]
    simp only [u,sum_sub_distrib,← mul_sum]
    exact (sub_le_self _ (mul_nonneg hz hn)).trans hs
  obtain ⟨t,ht,hh⟩ := deletion A hm hc hb (univ.erase i)
    (by simpa [hc] using card_erase_lt_of_mem (mem_univ i)) u hu hsum
  apply h
  refine ⟨t,ht,fun x => le_trans ?_ (hh x)⟩
  rw [sum_erase_eq_sub (mem_univ i),hui,zero_mul,sub_zero]
  simp only [u,sub_mul,mul_assoc,sum_sub_distrib,← mul_sum]
  linarith [mul_nonpos_of_nonneg_of_nonpos hz (hf x)]

lemma size_lower (A : Frame ι r) (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i ≤ 1) (h : ¬ Weighted A w) :
    r+2 < Fintype.card ι := by
  by_contra! hn
  exact h (small A univ (by rw [card_univ]; exact hn) w (fun i _ => hw i) hs)

lemma interior_bad (A : Frame ι r) (hm : below R m) (hc : Fintype.card ι = m)
    (hb : window R m r) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i ≤ 1)
    (h : ¬ Weighted A w) :
    ∃ u, (∀ i, 0 < u i) ∧ (∀ i, u i < 1) ∧ ∑ i, u i = 1 ∧ ¬ Weighted A u := by
  classical
  have H := size_lower A w hw hs h
  have hp : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  let u := fun i => w i + (1 - ∑ j, w j) / (m:ℝ)
  have le (i) : w i ≤ u i := le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr hs) hp.le)
  have ht : ∑ i, u i = 1 := by
    simp only [u,sum_add_distrib,sum_const,card_univ,hc,nsmul_eq_mul,
      mul_div_cancel₀ _ hp.ne']
    ring
  have hn : ¬ Weighted A u := by
    rintro ⟨t,ht,hx⟩
    exact h ⟨t,ht,fun x => (sum_le_sum (fun i _ =>
      mul_le_mul_of_nonneg_right (le i) (sq_nonneg _))).trans (hx x)⟩
  have hu (i) := (hw i).trans (le i)
  have hpos (i) : 0 < u i := by
    refine (hu i).lt_of_ne fun hz => ?_
    have hs' : ∑ j ∈ univ.erase i, u j ≤ 1 := by
      rw [sum_erase_eq_sub (mem_univ i),ht,← hz,sub_zero]
    obtain ⟨t,ht',hx⟩ := deletion A hm hc hb (univ.erase i)
      (by rw [card_erase_of_mem (mem_univ i),card_univ]; omega) u (fun j _ => hu j) hs'
    exact hn ⟨t,ht',fun x => by
      simpa only [sum_erase_eq_sub (mem_univ i),← hz,zero_mul,sub_zero] using hx x⟩
  refine ⟨u,hpos,fun i => ?_,ht,hn⟩
  have ne : (univ.erase i).Nonempty := by
    rw [← card_pos,card_erase_of_mem (mem_univ i),card_univ]; omega
  have hsum := sum_pos (fun j (_ : j ∈ univ.erase i) => hpos j) ne
  rw [sum_erase_eq_sub (mem_univ i),ht] at hsum
  exact sub_pos.mp hsum
omit [Fintype ι] in
lemma full_rescale (N : Frame ι k) (hn : full N) (u : ι → ℝ)
    (hp : ∀ i, 0 < u i) (hl : ∀ i, u i < 1) : full (rescale N u) := by
  intro x y he
  apply hn
  ext i
  have hh := congrFun he i
  simp only [rescale,mulVec,dotProduct,of_apply,mul_assoc,← mul_sum] at hh
  exact mul_left_cancel₀
    (Real.sqrt_pos_of_pos (inv_pos.mpr (mul_pos (hp i) (sub_pos.mpr (hl i))))).ne' hh

def Critical (A : Frame ι r) (w : ι → ℝ) : Prop :=
  full A ∧ Spherical A ∧ LinearIndependent ℝ (fun i => products (A i)) ∧ ¬ Weighted A w

def Paired (R m : ℕ) : Prop :=
  ∃ (r k : ℕ) (ι : Type) (_ : Fintype ι), Fintype.card ι = m ∧
    r + k = m ∧ 3 ≤ min r k ∧ min r k ≤ R ∧ m ≤ (min r k + 1).choose 2 ∧
    ∃ (B : Frame ι r) (N : Frame ι k) (u : ι → ℝ),
      (∀ i, 0 < u i) ∧ (∀ i, u i < 1) ∧ ∑ i, u i = 1 ∧
      Bᵀ * N = 0 ∧ full N ∧ Critical B u ∧ Critical (rescale N u) u

lemma pair_of_full (B : Frame ι r) (hm : below R m) (hc : Fintype.card ι = m)
    (hb : window R m r) (hf : full B) (u : ι → ℝ) (hp : ∀ i, 0 < u i)
    (hl : ∀ i, u i < 1) (ht : ∑ i, u i = 1) (hu : ¬ Weighted B u) : Paired R m := by
  let k := m-r
  have hw (i) := (hp i).le
  have h₁ := size_lower B u hw ht.le hu
  have hk : Fintype.card ι = r+k := by unfold k; omega
  obtain ⟨N,hN,ho⟩ := kernel_frame B hk.ge
  have hv : ¬ Weighted (rescale N u) u := fun h => hu (complement_at B N hk hN ho u hp hl h)
  have h₂ := size_lower _ u hw ht.le hv
  have ha := minimal_rigid B hm hc hb u hw ht.le hu
  have hkb : window R m k := by unfold window at *; omega
  have hd := minimal_rigid _ hm hc hkb u hw ht.le hv
  have hcard : m ≤ (min r k + 1).choose 2 := by
    rw [← hc]
    rcases le_total r k with he|he
    · rw [min_eq_left he]
      exact rigid_count ha
    · rw [min_eq_right he]
      exact rigid_count hd
  exact ⟨r,k,ι,inferInstance,hc,hk.symm.trans hc,by omega,by unfold window at hb; omega,
    hcard,B,N,u,hp,hl,ht,ho,hN,⟨hf,spherical_of_rigid ha,rigid_independent ha,hu⟩,
      full_rescale N hN u hp hl,spherical_of_rigid hd,rigid_independent hd,hv⟩

theorem minimal_paired (hm : below R m) (h : badSize R m) : Paired R m := by
  obtain ⟨r,ι,inst,hc,hb,A,w,hw,hs,hh⟩ := h
  obtain ⟨u,hp,hl,ht,hu⟩ := interior_bad A hm hc hb w hw hs hh
  let k := m-r
  have hf := size_lower A w hw hs hh
  have hk : Fintype.card ι = r+k := by unfold k; omega
  obtain ⟨N,hN,ho⟩ := kernel_frame A hk.ge
  have hv : ¬ Weighted (rescale N u) u := fun h => hu (complement_at A N hk hN ho u hp hl h)
  have hb' : window R m k := by unfold window at *; omega
  exact pair_of_full _ hm hc hb' (full_rescale N hN u hp hl) u hp hl ht hv

theorem reduce_size {n : ℕ} (h : badSize R n) :
    ∃ m, m ≤ n ∧ m ≤ (R+1).choose 2 ∧ Paired R m := by
  classical
  have he : ∃ m, badSize R m := ⟨n,h⟩
  have hg := minimal_paired (R := R) (m := Nat.find he) (fun _ => Nat.find_min he)
    (Nat.find_spec he)
  refine ⟨Nat.find he,Nat.find_min' he h,?_,hg⟩
  obtain ⟨r,k,ι,inst,_,_,_,hk,hc,_⟩ := hg
  exact hc.trans (Nat.choose_le_choose 2 (Nat.add_le_add_right hk 1))

/-- Every failure of the original conjecture forces a bounded pair of
weighted, full, centered ellipsoidal configurations. -/
theorem bounded_reduction {n : ℕ} (hr : r < n) (h : ¬ statement n r) :
    ∃ m, m ≤ n ∧ m ≤ (min r (n-r)+1).choose 2 ∧ Paired (min r (n-r)) m := by
  apply reduce_size
  unfold statement at h
  push Not at h
  obtain ⟨U,ho,hn⟩ := h
  have hp : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  refine ⟨r,Fin n,inferInstance,Fintype.card_fin n,by unfold window; omega,
    U,fun _ => (n:ℝ)⁻¹,fun _ => (inv_pos.mpr hp).le,?_,?_⟩
  · rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_inv_cancel₀ hp.ne']
  rintro ⟨s,hs,hx⟩
  have hg : Captures (signals U) r (n:ℝ)⁻¹ :=
    ⟨s,hs,fun x => by rw [mul_sum]; exact hx x⟩
  obtain ⟨e,he⟩ := matrix_capture ho (by simpa using hr.le) hg
  exact hn e (fun x => (inv_mul_le_iff₀ hp).mp (he x))

theorem rank_or_corank_two {n : ℕ} (hr : r < n) (h : min r (n-r) ≤ 2) :
    statement n r := by
  by_contra hn
  obtain ⟨m,_,_,p,k,ι,inst,_,_,hs,hb,_⟩ := bounded_reduction hr hn
  omega

end RA18
