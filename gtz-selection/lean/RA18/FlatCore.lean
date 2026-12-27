module
public import RA18.RatDiag
public import RA18.DualEquality
public import RA18.Projector
@[expose] public section
/-! Complementary selection, density and a limit argument for the
equal-row-length reduction. -/
open Matrix Finset Filter Topology
noncomputable section
namespace RA18.Uniform
variable {r k m n : ℕ} {b C : ℝ}

def Wins (U : Frame (Fin n) r) (b : ℝ) : Prop :=
  ∃ e : Fin r ↪ Fin n, ∀ x, x ⬝ᵥ x ≤ b * ((rows U e *ᵥ x) ⬝ᵥ (rows U e *ᵥ x))

def RationalDiag (U : Frame (Fin n) r) : Prop :=
  ∀ i, ∃ q : ℚ, (q:ℝ) = (U * Uᵀ) i i

def Bound (C : ℝ) : Prop :=
  ∀ n r : ℕ, 0 < r → r < n → ∀ U : Frame (Fin n) r, ortho U → Wins U (C*n)

def Flat (C : ℝ) : Prop :=
  ∀ n r : ℕ, 0 < r → r < n → ∀ U : Frame (Fin n) r, ortho U →
    (∀ i, (U * Uᵀ) i i = (r:ℝ)/n) → Wins U (C*n)

lemma Wins.mono {U : Frame (Fin n) r} {d : ℝ} (h : Wins U b) (hb : b ≤ d) :
    Wins U d := by
  obtain ⟨e,he⟩ := h
  exact ⟨e,fun x => (he x).trans (mul_le_mul_of_nonneg_right hb (self_nn _))⟩

theorem other (U : Frame (Fin n) r) (ho : ortho U) (hn : r ≤ n) :
    ∃ V : Frame (Fin n) (n-r), ortho V ∧ V * Vᵀ = 1 - U * Uᵀ ∧ Uᵀ * V = 0 := by
  obtain ⟨hh,hp,ht⟩ := Projector.properties ho
  have hi : (1 - U * Uᵀ) * (1 - U * Uᵀ) = 1 - U * Uᵀ := by
    rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,hp,sub_self,sub_zero]
  have he : (1 - U * Uᵀ).trace = ((n-r:ℕ):ℝ) := by
    rw [trace_sub,ht,trace_one,Fintype.card_fin,Nat.cast_sub hn]
  obtain ⟨V,hv,heq⟩ := Projector.factor _ (isHermitian_one.sub hh) hi he
  refine ⟨V,hv,heq,?_⟩
  change Uᵀ * U = 1 at ho
  change Vᵀ * V = 1 at hv
  have hz : Uᵀ * (V * Vᵀ) = 0 := by
    rw [heq,Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc,ho,Matrix.one_mul,sub_self]
  simpa only [Matrix.mul_assoc,hv,Matrix.mul_one,Matrix.zero_mul]
    using congrArg (fun M => M * V) hz


lemma swap {U : Frame (Fin n) r} {V : Frame (Fin n) k} (ho : ortho U)
    (hv : ortho V) (horth : Uᵀ * V = 0) (hn : n = r+k)
    (hb : 1 < b) (hg : Wins V b) : Wins U b := by
  have hp : 0 < b := zero_lt_one.trans hb
  let w := fun _ : Fin n => b⁻¹
  have hw (i) : 0 < w i := inv_pos.mpr hp
  have hl (i) : w i < 1 := inv_lt_one_of_one_lt₀ hb
  obtain ⟨e,he⟩ := hg
  have hVW : Weighted (rescale V w) w := by
    refine ⟨univ.map e,by simp,fun x => ?_⟩
    simp only [rescale_sq V w hw hl,sum_map,w,← mul_sum]
    have hh := (inv_mul_le_iff₀ hp).mpr (he x)
    rw [← norm_eq hv x] at hh
    simp only [dotProduct,← sq] at hh
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left hh
      (inv_nonneg.mpr (mul_nonneg (inv_nonneg.mpr hp.le)
        (sub_nonneg.mpr (inv_lt_one_of_one_lt₀ hb).le)))
  obtain ⟨S,hS,hx⟩ := complement_at U V (by simpa using hn) (ortho_full hv) horth w hw hl hVW
  have hcap : Captures (signals U) r b⁻¹ :=
    ⟨S,hS,fun x => by rw [mul_sum]; exact hx x⟩
  obtain ⟨e,hf⟩ := matrix_capture ho (by rw [Fintype.card_fin]; omega) hcap
  exact ⟨e,fun x => (inv_mul_le_iff₀ hp).mp (hf x)⟩


theorem by_rational (h : ∀ n r : ℕ, 0 < r → r < n → ∀ U : Frame (Fin n) r,
    ortho U → RationalDiag U → Wins U (C*n)) : Bound C := by
  classical
  intro n r hr hn U ho
  by_contra hbad
  let fail := {A : Frame (Fin n) r | full A ∧ ∀ e : Fin r ↪ Fin n,
    ∃ x, (C*n) * ((rows A e *ᵥ x) ⬝ᵥ (rows A e *ᵥ x)) < (A *ᵥ x) ⬝ᵥ (A *ᵥ x)}
  have op : IsOpen fail := by
    change IsOpen ({A : Frame (Fin n) r | full A} ∩ {A | ∀ e : Fin r ↪ Fin n,
      ∃ x, (C*n) * ((rows A e *ᵥ x) ⬝ᵥ (rows A e *ᵥ x)) < (A *ᵥ x) ⬝ᵥ (A *ᵥ x)})
    apply IsOpen.inter
    · simp only [full_iff]
      exact isOpen_ne_fun (continuous_id.matrix_transpose.matrix_mul continuous_id).matrix_det
        continuous_const
    simp only [Set.ofPred_forall,Set.ofPred_exists]
    refine isOpen_iInter_of_finite fun e => isOpen_iUnion fun x => isOpen_lt ?_ ?_
    · unfold rows; fun_prop
    · fun_prop
  have hu : U ∈ fail := by
    refine ⟨ortho_full ho,fun e => ?_⟩
    unfold Wins at hbad
    push Not at hbad
    obtain ⟨x,hx⟩ := hbad e
    exact ⟨x,(norm_eq ho x).symm ▸ hx⟩
  obtain ⟨B,hB,he⟩ := matrix_dense.exists_mem_open op ⟨U,hu⟩
  obtain ⟨e,hfloor⟩ := h n r hr hn _ (normalized hB) (rational_diag B hB)
  obtain ⟨x,hx⟩ := he e
  let A := liftQ B
  let z := root A *ᵥ x
  have hz : normalizeFrame A *ᵥ z = A *ᵥ x := by
    unfold normalizeFrame z
    rw [mulVec_mulVec,Matrix.mul_assoc,nonsing_inv_mul _ (root_unit hB),Matrix.mul_one]
  have hz' : rows (normalizeFrame A) e *ᵥ z = rows A e *ᵥ x :=
    funext fun i => congrFun hz (e i)
  specialize hfloor z
  rw [← norm_eq (normalized hB) z,hz,hz'] at hfloor
  exact hx.not_ge hfloor

theorem closed {U : Frame (Fin n) r} :
    IsClosed {b : ℝ | Wins U b} := by
  unfold Wins
  simp only [Set.ofPred_exists,Set.ofPred_forall]
  refine isClosed_iUnion_of_finite fun e => isClosed_iInter fun x =>
    isClosed_le continuous_const ?_
  fun_prop

#print axioms by_rational
#print axioms swap


lemma at_limit (U : Frame (Fin n) r) (y : ℝ)
    (h : ∀ d : ℕ, 1 < d → Wins U (y / (1-1/(d:ℝ)))) : Wins U y := by
  have ht : Tendsto (fun d : ℕ => y / (1-1/(d:ℝ))) atTop (𝓝 y) := by
    have h1 := (tendsto_const_nhds (x := (1:ℝ))).div_atTop
      (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa using! (tendsto_const_nhds (x := y)).div
      ((tendsto_const_nhds (x := (1:ℝ))).sub h1) (by norm_num)
  exact (closed (U := U)).mem_of_tendsto ht
    ((eventually_gt_atTop 1).mono fun d hd => h d hd)

theorem all_iff : Conjecture ↔ Bound 1 := by
  unfold Bound Wins Conjecture statement floorAt
  simp only [one_mul]
  rfl

theorem by_flatten (hc : 1 ≤ C)
    (h : ∀ n r : ℕ, 0 < r → r < n → ∀ V : Frame (Fin n) r, ortho V → RationalDiag V →
        ∀ b : ℝ, 0 < b → (∀ i, b ≤ (V * Vᵀ) i i) → Wins V (C*r/b))
    (hn : r < n) (hr : 0 < r) (U : Frame (Fin n) r) (hu : ortho U)
    (hq : RationalDiag U) (d : ℕ) (hd : 1 < d)
    (ht : ∀ i, (U * Uᵀ) i i ≤ 1/(d:ℝ)) :
    Wins U (C*n/(1-1/(d:ℝ))) := by
  obtain ⟨V,hv,hv',hor⟩ := other U hu hn.le
  have hrat : RationalDiag V := by
    intro i
    obtain ⟨q,hq⟩ := hq i
    exact ⟨1-q,by simp [hv',hq]⟩
  have hd' : (1:ℝ) < d := by exact_mod_cast hd
  have hp := sub_pos.mpr (show 1/(d:ℝ) < 1 by rw [one_div]; exact inv_lt_one_of_one_lt₀ hd')
  have hvb (i) : 1-1/(d:ℝ) ≤ (V * Vᵀ) i i := by
    rw [hv',Matrix.sub_apply,Matrix.one_apply_eq]
    exact sub_le_sub_left (ht i) _
  have hwin := h n (n-r) (by omega) (by omega) V hv hrat _ hp hvb
  have hgt : 1 < C*n/(1-1/(d:ℝ)) := by
    rw [lt_div_iff₀ hp,one_mul]
    have hn' : 1 < (n:ℝ) := by exact_mod_cast (by omega : 1 < n)
    exact lt_of_lt_of_le (by linarith [show 0 < 1/(d:ℝ) by positivity] : 1-1/(d:ℝ) < (n:ℝ))
      (le_mul_of_one_le_left (by positivity) hc)
  apply swap hu hv hor (by omega) hgt
  exact hwin.mono (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (by exact_mod_cast Nat.sub_le n r) (by linarith)) hp.le)

end RA18.Uniform
