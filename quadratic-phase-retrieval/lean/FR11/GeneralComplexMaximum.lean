module

public import FR11.GeneralComplexCompact

/-!
# Compactness of the operator family and the outer maximum
-/

@[expose] public section
noncomputable section

open Matrix Complex
open scoped Matrix.Norms.Elementwise RealInnerProductSpace

namespace FR11.Stability

open Pauli

variable {d m : ℕ} {A : Family ℂ d m}

theorem inner_bound {X H : Mat d} (hx : X.IsHermitian) (hh : H.IsHermitian) :
    normSq (trace (X*H)) ≤ frob X * frob H := by
  rw [trace_normSq hx hh,← inner_encode hx hh,← normSq_encode hx,← normSq_encode hh,← mul_pow,
    sq_le_sq,abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)),← Real.norm_eq_abs]
  exact norm_inner_le_norm _ _

theorem frob_nonneg {H : Mat d} (hh : H.IsHermitian) : 0 ≤ frob H := by
  rw [← normSq_encode hh]
  exact sq_nonneg _

theorem contractive_rescale (ha : ∀ i, (A i).IsHermitian) :
    ∃ t : ℝ, 0 < t ∧ Contractive (fun i => t • A i) := by
  let R := ∑ i, frob (A i)
  have hr : 0 ≤ R := Finset.sum_nonneg (fun i _ => frob_nonneg (ha i))
  let t := (1+R)⁻¹
  have ht : 0 < t := by dsimp [t]; positivity
  have hu : t^2 * R ≤ 1 := by
    unfold t
    rw [inv_pow,inv_mul_eq_div,div_le_one (by positivity)]
    nlinarith [sq_nonneg R]
  refine ⟨t,ht,?_⟩
  intro H hh
  have he : energy A H ≤ R * frob H := by
    unfold R
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum (fun i _ => inner_bound (ha i) hh)
  have hf : energy (fun i => t • A i) H = t^2 * energy A H := by
    simp only [energy,Matrix.smul_mul,trace_smul,Complex.real_smul,normSq_mul,normSq_ofReal,sq,← Finset.mul_sum]
  rw [hf]
  refine (mul_le_mul_of_nonneg_left he (sq_nonneg _)).trans ?_
  rw [← mul_assoc]
  exact mul_le_of_le_one_left (frob_nonneg hh) hu

theorem feasible_iff_positive (hd : 0 < d) :
    Feasible ℂ d m ↔ ∃ g, 0 < g ∧ Attainable d m g := by
  constructor
  · rintro ⟨B,hb,hr⟩
    obtain ⟨t,ht,hc⟩ := contractive_rescale hb
    let A : Family ℂ d m := fun j => t • B j
    have ha : ∀ i, (A i).IsHermitian := fun i => (hb i).smul (IsSelfAdjoint.all _)
    obtain ⟨g,hg,hs⟩ := (stable_iff_retrieves hd).mpr hr
    refine ⟨t^2*g,mul_pos (sq_pos_of_pos ht) hg,A,ha,hc,fun H he => ?_⟩
    have hh : energy A H = t^2 * energy B H := by
      simp only [A,energy,Matrix.smul_mul,trace_smul,Complex.real_smul,normSq_mul,
        normSq_ofReal,sq,← Finset.mul_sum]
    rw [hh,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hs H he) (sq_nonneg _)
  · rintro ⟨g,hg,A,ha,_,hs⟩
    exact ⟨A,ha,hs.retrieves hg⟩

theorem row_bound (ha : ∀ i, (A i).IsHermitian) (hc : Contractive A) (j : Fin m) :
    frob (A j) ≤ 1 := by
  have he : normSq (trace (A j * A j)) ≤ energy A (A j) :=
    Finset.single_le_sum (f := fun i => normSq (trace (A i * A j)))
      (fun _ _ => normSq_nonneg _) (Finset.mem_univ j)
  rw [trace_normSq (ha j) (ha j),← frob_trace (ha j)] at he
  nlinarith [he.trans (hc _ (ha j))]

abbrev Data (d m : ℕ) := (Fin m → Coordinates d) × ℝ

def readRows (x : Data d m) : Family ℂ d m := fun i => decode (x.1 i)

theorem readRows_continuous (i : Fin m) :
    Continuous (fun x : Data d m => readRows x i) :=
  decode_continuous.comp ((continuous_apply i).comp continuous_fst)

def parameters (d m : ℕ) : Set (Data d m) :=
  Metric.closedBall 0 1 ∩ {x | Contractive (readRows x) ∧ Stable (readRows x) x.2}

theorem compact_parameters : IsCompact (parameters d m) := by
  apply (isCompact_closedBall _ _).inter_right
  rw [Set.ofPred_and]
  apply IsClosed.inter
  · unfold Contractive
    rw [Set.ofPred_forall]
    apply isClosed_iInter
    intro H
    rw [Set.ofPred_forall]
    apply isClosed_iInter
    intro _
    apply isClosed_le _ continuous_const
    apply continuous_finsetSum
    intro j _
    exact continuous_normSq.comp ((readRows_continuous j).matrix_mul continuous_const).matrix_trace
  · unfold Stable
    rw [Set.ofPred_forall]
    apply isClosed_iInter
    intro u
    rw [Set.ofPred_forall]
    apply isClosed_iInter
    intro v
    apply isClosed_le (continuous_snd.mul continuous_const)
    apply continuous_finsetSum
    intro j _
    exact continuous_normSq.comp ((readRows_continuous j).matrix_mul continuous_const).matrix_trace

theorem zero_parameters : (0 : Data d m) ∈ parameters d m := by
  refine ⟨by simp [Metric.mem_closedBall],?_,?_⟩
  · intro H hh
    have hz : readRows (0 : Data d m) = 0 := by
      funext i
      change (1/2 : ℝ) • hermitize d (0 : Matrix (Fin d) (Fin d) ℝ) = 0
      rw [map_zero,smul_zero]
    simpa [energy,hz] using frob_nonneg hh
  · intro H _
    rw [Prod.snd_zero,zero_mul]
    exact energy_nonneg _ _

theorem attainable_parameters (hd : 0 < d) {g : ℝ} (hp : 0 ≤ g)
    (hg : Attainable d m g) : ∃ x ∈ parameters d m, x.2 = g := by
  have hu := gain_bound_full hg hd
  obtain ⟨A,ha,hc,hs⟩ := hg
  let x : Data d m := (fun i => encode (A i),g)
  have he : readRows x = A := funext (fun i => decode_encode (ha i))
  refine ⟨x,⟨?_,he.symm ▸ hc,?_⟩,rfl⟩
  · rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def,max_le_iff]
    refine ⟨(pi_norm_le_iff_of_nonneg (by norm_num)).mpr ?_,?_⟩
    · intro i
      change ‖encode (A i)‖ ≤ 1
      nlinarith [normSq_encode (ha i),row_bound ha hc i]
    · simpa only [x,Real.norm_eq_abs,abs_of_nonneg hp]
  · rw [he]
    exact hs

/-- The maximization is taken over all Hermitian ambient contractions. -/
theorem maximum_exists (hd : 0 < d) (m : ℕ) :
    ∃ g, IsGreatest {g | Attainable d m g} g := by
  obtain ⟨x,⟨_,hc,hs⟩,hx⟩ := (compact_parameters (d := d) (m := m)).exists_isMaxOn
    ⟨0,zero_parameters⟩ continuous_snd.continuousOn
  refine ⟨x.2,⟨readRows x,fun _ => decode_hermitian _,hc,hs⟩,?_⟩
  intro g hg
  rcases le_total g 0 with hp | hp
  · exact hp.trans (hx (a := 0) zero_parameters)
  obtain ⟨z,hz,rfl⟩ := attainable_parameters hd hp hg
  exact hx hz

theorem minimax (hd : 0 < d) (m : ℕ) :
    ∃ g, IsGreatest {g | Attainable d m g} g ∧ (0 < g ↔ Feasible ℂ d m) := by
  obtain ⟨g,hg⟩ := maximum_exists hd m
  refine ⟨g,hg,?_⟩
  rw [feasible_iff_positive hd]
  exact ⟨fun hp => ⟨g,hp,hg.1⟩,fun ⟨_,hp,hs⟩ => hp.trans_le (hg.2 hs)⟩

end FR11.Stability
