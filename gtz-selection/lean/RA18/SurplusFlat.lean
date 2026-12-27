module
public import RA18.Surplus
@[expose] public section

/-! Equal row lengths and isotropic directions at fixed rank. -/
open Matrix Finset Filter Topology
noncomputable section

namespace RA18.Surplus
open RA18.Uniform
variable {n k r : ℕ} {C : ℝ}

/-- The equal-length bound over all numbers of rows, at a single rank. -/
def FlatAt (k : ℕ) (C : ℝ) : Prop :=
  ∀ n : ℕ, k < n → ∀ V : Frame (Fin n) k, ortho V →
    (∀ i, (V * Vᵀ) i i = (k:ℝ)/n) → Wins V (C*n)

/-- Exact pullback for normalized row directions when all leverages are rational. -/
private theorem of_rat (hr : 0 < r) (hn : r < n) (V : Frame (Fin n) r) (ho : ortho V)
    (hq : RationalDiag V) (hy : ∀ i, 0 < (V * Vᵀ) i i) (h : FlatAt r C) :
    ∃ S : Finset (Fin n), S.card ≤ r ∧ ∀ x,
      x ⬝ᵥ x ≤ (C*r) * ∑ i ∈ S, ((V *ᵥ x) i)^2 / (V * Vᵀ) i i := by
  obtain ⟨L,hL,p,hp,he⟩ := multiplicities (fun i => (V * Vᵀ) i i) hq
    hy
  have hL' : (0:ℝ) < L := by exact_mod_cast hL
  let T := (i : Fin n) × Fin (p i)
  let m := Fintype.card T
  let E : Fin m ≃ T := (Fintype.equivFin T).symm
  let tag := fun i : Fin m => (E i).1
  have hcard : m = ∑ i, p i := by simp [m,T,Fintype.card_sigma]
  have hm : r < m := by
    apply hn.trans_le
    rw [hcard]
    simpa using sum_le_sum (s := univ) (fun i _ => (show 1 ≤ p i from hp i))
  have htotal : ∑ i, (V * Vᵀ) i i = (r:ℝ) := by
    change Matrix.trace (V * Vᵀ) = _
    rw [trace_mul_comm,show Vᵀ * V = 1 from ho,trace_one,Fintype.card_fin]
  have hm' : (m:ℝ) = (L:ℝ) * r := by
    rw [hcard,Nat.cast_sum]
    simp_rw [he]
    rw [← Finset.mul_sum,htotal]
  let s := fun i => (Real.sqrt (p i:ℝ))⁻¹
  have hs (i) : s i ^ 2 = 1 / (p i:ℝ) := by
    unfold s
    rw [inv_pow,Real.sq_sqrt (Nat.cast_nonneg _),one_div]
  let A : Frame (Fin n) r := Matrix.of fun i j => s i * V i j
  let W := A.submatrix tag id
  have ho' : ortho W := by
    unfold ortho
    ext j k
    calc
      (Wᵀ * W) j k = ∑ a : Fin m, A (tag a) j * A (tag a) k := rfl
      _ = ∑ t : T, A t.1 j * A t.1 k := E.sum_comp (fun t : T => A t.1 j * A t.1 k)
      _ = ∑ i, (p i:ℝ) * (A i j * A i k) := by simp [T,Fintype.sum_sigma,nsmul_eq_mul]
      _ = ∑ i, V i j * V i k := by
        apply sum_congr rfl
        intro i _
        have huv : A i j * A i k = (s i)^2 * (V i j * V i k) := by
          simp only [A,of_apply]
          ring
        have hp' : 0 < (p i:ℝ) := by exact_mod_cast hp i
        rw [huv,hs]
        field_simp
      _ = _ := congrFun (congrFun ho j) k
  have hwn (a) : (W * Wᵀ) a a = (r:ℝ) / m := by
    calc
      _ = (s (tag a))^2 * (V * Vᵀ) (tag a) (tag a) := by
        simp only [Matrix.mul_apply,transpose_apply,W,submatrix_apply,A,of_apply,id_eq,Finset.mul_sum]
        exact sum_congr rfl fun j _ => by ring
      _ = _ := by
        have hx := hy (tag a)
        have hr' : (0:ℝ) < r := by exact_mod_cast hr
        rw [hs,he,hm']
        field_simp
  obtain ⟨e,hE⟩ := h m hm W ho' hwn
  have hd : (rows W e).det ≠ 0 := by
    intro hz
    obtain ⟨x,hx,hz⟩ := exists_mulVec_eq_zero_iff.mpr hz
    specialize hE x
    rw [hz,zero_dotProduct,mul_zero] at hE
    exact (self_pos hx).not_ge hE
  have hi : Function.Injective (tag ∘ e) := by
    intro i j hij
    by_contra hne
    exact hd (det_zero_of_row_eq hne (show rows W e i = rows W e j from congrArg A hij))
  let g : Fin r ↪ Fin n := ⟨tag ∘ e,hi⟩
  refine ⟨univ.map g,by simp,fun x => ?_⟩
  have hrow (i : Fin r) : (rows W e *ᵥ x) i = s (g i) * (rows V g *ᵥ x) i := by
    change (∑ j, s (g i) * V (g i) j * x j) = s (g i) * (∑ j, V (g i) j * x j)
    simp [mul_assoc,Finset.mul_sum]
  refine (hE x).trans_eq ?_
  rw [hm',sum_map,dotProduct,mul_sum,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [hrow,← sq,mul_pow,hs,he]
  change C * ((L:ℝ) * r) * (1 / _ * ((V *ᵥ x) (g i)) ^ 2) = _
  field_simp

set_option maxHeartbeats 550000 in
/-- Passing to rational coordinates preserves strict failure, since the
diagonal of the orthogonal projection varies continuously on full rank. -/
theorem of_flat (hr : 0 < r) (hn : r < n) (h : FlatAt r C) : Spherical n r (C*r) := by
  intro V ho hy
  by_contra! hbad
  let q (A : Frame (Fin n) r) (i : Fin n) := (A * (Aᵀ * A)⁻¹ * Aᵀ) i i
  have hq (i) : q V i = (V * Vᵀ) i i := by
    simp [q,show Vᵀ * V = 1 from ho]
  have hv (i) : 0 < q V i := by rw [hq]; exact hy i
  have hc : ContinuousAt (fun A : Frame (Fin n) r => (Aᵀ * A)⁻¹) V := by
    exact (continuousAt_matrix_inv (Vᵀ * V) (by
      rw [Ring.inverse_eq_inv']
      exact continuousAt_inv₀ (full_iff.mp (ortho_full ho)))).comp (f := fun A : Frame (Fin n) r => Aᵀ * A) (x := V)
      (continuous_id.matrix_transpose.matrix_mul continuous_id).continuousAt
  have hcq (i) : ContinuousAt (fun A => q A i) V := by
    let F (p : Frame (Fin n) r × Matrix (Fin r) (Fin r) ℝ) := (p.1 * p.2 * p.1ᵀ) i i
    have hF : Continuous F := by unfold F; fun_prop
    exact hF.continuousAt.comp (x := V)
      (f := fun A : Frame (Fin n) r => (A,(Aᵀ * A)⁻¹)) (continuousAt_id.prodMk hc)
  have hd : ∀ᶠ A in 𝓝 V, full A := by
    have op : IsOpen {A : Frame (Fin n) r | full A} := by
      simp only [full_iff]
      exact isOpen_ne_fun (continuous_id.matrix_transpose.matrix_mul continuous_id).matrix_det
        continuous_const
    exact op.mem_nhds (ortho_full ho)
  have hp : ∀ᶠ A in 𝓝 V, ∀ i, 0 < q A i :=
    eventually_all.mpr fun i => (hcq i).eventually (lt_mem_nhds (hv i))
  have hfail : ∀ᶠ A in 𝓝 V, ∀ S : Finset (Fin n), S.card ≤ r → ∃ x,
      (C*r) * ∑ i ∈ S, ((A *ᵥ x) i)^2 / q A i < (A *ᵥ x) ⬝ᵥ (A *ᵥ x) := by
    apply eventually_all.mpr
    intro S
    by_cases hS : S.card ≤ r
    · obtain ⟨x,hx⟩ := hbad S hS
      have h1 : ContinuousAt (fun A => (C*r) * ∑ i ∈ S, ((A *ᵥ x) i)^2 / q A i) V := by
        apply continuousAt_const.mul
        refine tendsto_finsetSum _ fun i _ => ?_
        have hj : ContinuousAt (fun A => ((A *ᵥ x) i)^2) V := by fun_prop
        exact hj.div (hcq i) (hv i).ne'
      have h2 : ContinuousAt (fun A => (A *ᵥ x) ⬝ᵥ (A *ᵥ x)) V := by fun_prop
      have ht := h1.eventually_lt h2 (by simpa only [hq,norm_eq ho x] using hx)
      exact ht.mono (fun A he _ => ⟨x,he⟩)
    exact Eventually.of_forall (fun _ hs => (hS hs).elim)
  obtain ⟨T,hT,hO,hV⟩ := mem_nhds_iff.mp (hd.and (hp.and hfail))
  obtain ⟨B,hB⟩ := matrix_dense.exists_mem_open hO ⟨V,hV⟩
  obtain ⟨hf,hp',hh⟩ := hT hB
  let A := liftQ B
  let U := normalizeFrame A
  have he (i) : q A i = (U * Uᵀ) i i := by
    have heq := rational_projection B hf
    rw [Matrix.map_mul,Matrix.map_mul] at heq
    have hi : ((Bᵀ * B)⁻¹).map (Rat.castHom ℝ) = (Aᵀ * A)⁻¹ := by
      symm
      apply Matrix.inv_eq_left_inv
      rw [show Aᵀ * A = ((Bᵀ * B).map (Rat.castHom ℝ)) by rw [Matrix.map_mul];rfl]
      rw [← Matrix.map_mul,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr ((lift_full B).mp hf))]
      exact Matrix.map_one _ (map_zero _) (map_one _)
    rw [hi] at heq
    exact congrFun (congrFun heq i) i
  obtain ⟨S,hS,hx⟩ := of_rat hr hn U (normalized hf) (rational_diag B hf)
    (fun i => (hp' i).trans_eq (he i)) h
  obtain ⟨x,hx'⟩ := hh S hS
  let z := root A *ᵥ x
  have hz : U *ᵥ z = A *ᵥ x := by
    unfold U normalizeFrame z
    rw [mulVec_mulVec,Matrix.mul_assoc,nonsing_inv_mul _ (root_unit hf),Matrix.mul_one]
  specialize hx z
  rw [← norm_eq (show ortho U from normalized hf) z] at hx
  change (U *ᵥ z) ⬝ᵥ (U *ᵥ z) ≤ _ at hx
  simp only [← he,hz] at hx
  exact hx'.not_ge hx

#print axioms of_flat

/-- Equivalence at each rank, before any passage across ranks. -/
theorem flat_iff (hr : 0 < r) (hc : 0 < C) :
    FlatAt r C ↔ ∀ n : ℕ, r < n → Spherical n r (C*r) := by
  refine ⟨fun h _ hn => of_flat hr hn h,fun h n hn V hv he => ?_⟩
  have hr' : 0 < (r:ℝ) := by exact_mod_cast hr
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hr.trans hn
  obtain ⟨S,hS,hs⟩ := h n hn V hv (fun i => by rw [he]; positivity)
  have hcap : Captures (signals V) r (C*n)⁻¹ := by
    refine ⟨S,hS,fun x => ?_⟩
    have hnorm : ∑ i, (signals V i x)^2 = x ⬝ᵥ x := by
      simpa only [signals,dotProduct,sq] using RA18.norm_eq hv x
    rw [hnorm,inv_mul_le_iff₀ (mul_pos hc hn')]
    refine (hs x).trans_eq ?_
    simp_rw [he]
    rw [← sum_div]
    unfold signals
    field_simp
  obtain ⟨e,he⟩ := matrix_capture hv (by simpa using hn.le) hcap
  exact ⟨e,fun x => (inv_mul_le_iff₀ (mul_pos hc hn')).mp (he x)⟩

/-- A bound for equal-length frames at one large rank reaches the entire
smaller-rank problem with an explicit multiplicative loss. -/
theorem transfer (hr : 0 < r) (hk : 1 < k) (hd : 2 * Higher.count r ≤ k+r)
    (hc : 1 ≤ C) (h : FlatAt k C) :
    ceilingSq r * ((k:ℝ)+r+1-2*Higher.count r) ≤ C*k := by
  have hb : 1 < C*k :=
    lt_of_lt_of_le (by exact_mod_cast hk : 1 < (k:ℝ))
      (le_mul_of_one_le_left (Nat.cast_nonneg _) hc)
  rw [← Nat.cast_add]
  exact finite hb hr (by omega) hd (by
    rw [Nat.add_sub_cancel]
    exact of_flat (by omega) (by omega) h)

/-- Testing equal-length selection at any unbounded set of ranks tests
the universal bound on arbitrary frames. -/
theorem cofinal_flat (hc : 1 ≤ C) :
    Bound C ↔ ∃ᶠ k : ℕ in atTop, FlatAt k C := by
  constructor
  · intro h
    exact ((eventually_gt_atTop 0).mono (fun k hk => (show FlatAt k C from
      fun n hn V ho _ => h n k hk hn V ho))).frequently
  intro h n r hr hn U ho
  have hh : ceilingSq r ≤ C := by
    apply (cofinal hc hr).mpr
    exact (h.and_eventually (eventually_gt_atTop 0)).mono fun k hk =>
      of_flat hk.2 (by omega) hk.1
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hr.trans hn
  have ht := (div_le_iff₀ hn').mp ((normalized_le hr hn).trans hh)
  obtain ⟨e,hdet,he⟩ := (t_sq_le_iff hr hn _).mp ht U ho
  refine ⟨e,fun x => ?_⟩
  simpa only [mulVec_mulVec,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet),one_mulVec]
    using he (rows U e *ᵥ x)

#print axioms flat_iff
#print axioms transfer
#print axioms cofinal_flat
end RA18.Surplus
