module
public import RA18.Reduction
@[expose] public section
/-! Integral replication and the exact rank-bounded equivalence. -/
open Matrix Finset Filter
noncomputable section
namespace RA18
variable {ι : Type} [Fintype ι] {r n R : ℕ}

lemma raw_select {A : Frame (Fin n) r} (ha : full A) (h : statement n r) :
    ∃ e : Fin r ↪ Fin n, (rows A e).det ≠ 0 ∧ ∀ x,
      ∑ i, ((A *ᵥ x) i)^2 ≤ (n:ℝ) * ∑ j, ((A *ᵥ x) (e j))^2 := by
  obtain ⟨e,he⟩ := h (normalizeFrame A) (normalized ha)
  have hd := (psd_iff A e).mp ((normalize_iff ha e).mp (by simpa using he))
  refine ⟨e,fun hz => ?_,fun x => ?_⟩
  · obtain ⟨x,hx,heq⟩ := exists_mulVec_eq_zero_iff.mpr hz
    have hle := hd x
    rw [heq,zero_dotProduct,mul_zero] at hle
    exact hx (ha ((dotProduct_self_eq_zero.mp (le_antisymm hle (self_nn _))).trans
      (A.mulVec_zero).symm))
  · have he' := hd x
    rw [Fintype.card_fin] at he'
    simp only [sq]
    exact he'

theorem replicate_rows (A : Frame ι r) (ha : full A) (hr : r < Fintype.card ι)
    (h : ∀ n, r < n → statement n r) (p : ι → ℕ) (hp : ∀ i, 0 < p i) :
    ∃ s : Finset ι, s.card ≤ r ∧ ∀ x, ∑ i, (p i : ℝ) * ((A *ᵥ x) i)^2 ≤
      (∑ i, (p i : ℝ)) * ∑ i ∈ s, ((A *ᵥ x) i)^2 := by
  let T := (i : ι) × Fin (p i)
  let n := Fintype.card T
  let E : Fin n ≃ T := (Fintype.equivFin T).symm
  let tag := fun i : Fin n => (E i).1
  have hc : n = ∑ i, p i := by simp [n,T,Fintype.card_sigma]
  have hn : r < n := by
    apply hr.trans_le
    rw [hc]
    simpa using sum_le_sum (s := univ) (fun i _ => (show 1 ≤ p i from hp i))
  let B := A.submatrix tag id
  have hb : full B := by
    intro x y hxy
    apply ha
    ext i
    have he : tag (E.symm ⟨i,⟨0,hp i⟩⟩) = i := by simp [tag]
    have eq := congrFun hxy (E.symm ⟨i,⟨0,hp i⟩⟩)
    change (A *ᵥ x) (tag _) = (A *ᵥ y) (tag _) at eq
    rwa [he] at eq
  obtain ⟨e,he,hx⟩ := raw_select hb (h n hn)
  have hi : Function.Injective (tag ∘ e) := by
    intro i j hij
    by_contra hne
    exact he (det_zero_of_row_eq hne (show rows B e i = rows B e j from congrArg A hij))
  let f : Fin r ↪ ι := ⟨tag ∘ e,hi⟩
  refine ⟨univ.map f,by simp,fun x => ?_⟩
  have eq : ∑ i, ((B *ᵥ x) i)^2 = ∑ i, (p i : ℝ) * ((A *ᵥ x) i)^2 := by
    refine (E.sum_comp (fun t => ((A *ᵥ x) t.1)^2)).trans ?_
    simp [T,Fintype.sum_sigma,nsmul_eq_mul]
  have hn' : (n:ℝ) = ∑ i, (p i : ℝ) := by exact_mod_cast hc
  rw [← eq,← hn',sum_map]
  exact hx x

/-- A fixed rank with the original property at all sizes permits every
real weighting of a full matrix. -/
theorem weighted_of_uniform (A : Frame ι r) (ha : full A) (hr : r < Fintype.card ι)
    (h : ∀ n, r < n → statement n r)
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i ≤ 1) : Weighted A w := by
  classical
  by_contra hn
  unfold Weighted at hn
  push Not at hn
  have eventuallyBad : ∀ᶠ k : ℕ in atTop, ∀ s : Finset ι, s.card ≤ r → ∃ x,
      ((k:ℝ) + Fintype.card ι) * (∑ i ∈ s, ((A *ᵥ x) i)^2) <
        (k:ℝ) * ∑ i, w i * ((A *ᵥ x) i)^2 := by
    rw [Filter.eventually_all]
    intro s
    by_cases ht : s.card ≤ r
    · obtain ⟨x,hx⟩ := hn s ht
      let L := ∑ i ∈ s, ((A *ᵥ x) i)^2
      let T := ∑ i, w i * ((A *ᵥ x) i)^2
      have he := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
        (eventually_gt_atTop ((Fintype.card ι:ℝ) * L / (T-L)))
      filter_upwards [he] with k hk
      refine fun _ => ⟨x,?_⟩
      change ((k:ℝ) + Fintype.card ι) * L < (k:ℝ) * T
      linarith [(div_lt_iff₀ (show 0 < T-L from sub_pos.mpr hx)).mp hk]
    exact Eventually.of_forall (fun _ he => (ht he).elim)
  obtain ⟨k,hk⟩ := eventuallyBad.exists
  let p := fun i => ⌊(k:ℝ) * w i⌋₊ + 1
  obtain ⟨s,hs',he⟩ := replicate_rows A ha hr h p (fun _ => Nat.succ_pos _)
  obtain ⟨x,hx⟩ := hk s hs'
  have hlow : (k:ℝ) * ∑ i, w i * ((A *ᵥ x) i)^2 ≤
      ∑ i, (p i : ℝ) * ((A *ᵥ x) i)^2 := by
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by simpa [p] using (Nat.lt_floor_add_one
      ((k:ℝ)*w i)).le) (sq_nonneg _)
  have hhigh : ∑ i, (p i : ℝ) ≤ (k:ℝ) + Fintype.card ι := by
    have hab (i) : (p i : ℝ) ≤ (k:ℝ)*w i + 1 := by
      simp only [p,Nat.cast_add,Nat.cast_one]
      exact add_le_add_left (Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (hw i))) 1
    apply (sum_le_sum (s := univ) (fun i _ => hab i)).trans
    rw [sum_add_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul,mul_one]
    exact add_le_add_left (mul_le_of_le_one_right (Nat.cast_nonneg k) hs) _
  exact hx.not_ge ((hlow.trans (he x)).trans (mul_le_mul_of_nonneg_right hhigh
    (sum_nonneg fun i _ => sq_nonneg _)))

def Band (R : ℕ) : Prop :=
  ∀ n r : ℕ, 1 ≤ r → r < n → min r (n-r) ≤ R → statement n r

theorem paired_iff (R : ℕ) :
    Band R ↔ ∀ m, m ≤ (R+1).choose 2 → ¬Paired R m := by
  constructor
  · intro h m _ hp
    obtain ⟨r,k,ι,inst,hc,he,hmin,hmax,_,B,N,u,hu,_,ht,_,_,hb,hn⟩ := hp
    have good (d : ℕ) (hd : d ≤ R) (hd' : 1 ≤ d) (hlt : d < Fintype.card ι)
        (C : Frame ι d) (hh : Critical C u) : False :=
      hh.2.2.2 (weighted_of_uniform C hh.1 hlt
        (fun n hh => h n d hd' hh (le_trans (min_le_left _ _) hd))
        u (fun i => (hu i).le) ht.le)
    rcases le_total r k with hr|hk
    · exact good r (by omega) (by omega) (by omega) B hb
    · exact good k (by omega) (by omega) (by omega) _ hn
  intro h n r _ hr hmin
  by_contra hn
  obtain ⟨m,_,hm,hp⟩ := bounded_reduction hr hn
  apply h m (hm.trans (Nat.choose_le_choose _ (by omega)))
  obtain ⟨d,k,ι,inst,hc,he,hl,hu,ha,hb⟩ := hp
  exact ⟨d,k,ι,inst,hc,he,hl,hu.trans hmin,ha,hb⟩

theorem universal_paired_iff :
    Conjecture ↔ ∀ R m, m ≤ (R+1).choose 2 → ¬Paired R m := by
  constructor
  · exact fun h R => (paired_iff R).mp (fun n r hr hn _ => h n r hr hn)
  exact fun h n r hr hn => (paired_iff r).mpr (h r) n r hr hn (min_le_left _ _)

theorem rank_three_band : Band 3 ↔ ¬ Paired 3 6 := by
  rw [paired_iff]
  constructor
  · exact fun h => h 6 (by decide)
  intro h m hm hp
  have hl : 6 ≤ m := by
    obtain ⟨r,k,ι,inst,_,he,hs,_⟩ := hp
    omega
  have he : m = 6 := le_antisymm (hm.trans (by decide)) hl
  exact h (he ▸ hp)

end RA18
