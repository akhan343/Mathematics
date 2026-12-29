module

public import FR11.GeneralCompact

/-!
# Compactness of the operator family and the outer maximum
-/

@[expose] public section
noncomputable section

open Matrix
open scoped Matrix.Norms.Elementwise RealInnerProductSpace

namespace FR11.RealStability

variable {d m : ℕ} {A : Family ℝ d m}

theorem inner_bound {X H : Mat d} (hx : X.IsHermitian) (hh : H.IsHermitian) :
    trace (X*H)^2 ≤ frob X * frob H := by
  rw [← inner_encode hx hh,← normSq_encode hx,← normSq_encode hh,← mul_pow,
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
    simp only [energy,Matrix.smul_mul,trace_smul,smul_eq_mul,mul_pow,← Finset.mul_sum]
  rw [hf]
  refine (mul_le_mul_of_nonneg_left he (sq_nonneg _)).trans ?_
  rw [← mul_assoc]
  exact mul_le_of_le_one_left (frob_nonneg hh) hu

theorem feasible_iff_positive (hd : 0 < d) :
    Feasible ℝ d m ↔ ∃ g, 0 < g ∧ Attainable d m g := by
  constructor
  · rintro ⟨B,hb,hr⟩
    obtain ⟨t,ht,hc⟩ := contractive_rescale hb
    let A : Family ℝ d m := fun j => t • B j
    have ha : ∀ i, (A i).IsHermitian := fun i => (hb i).smul (IsSelfAdjoint.all _)
    have hn : Nonsingular A := by
      intro u v h
      apply (retrieves_iff_nonsingular hb).mp hr u v
      intro j
      have he := h j
      rw [show A j = t • B j from rfl,smul_mulVec,dotProduct_smul,smul_eq_mul] at he
      exact (mul_eq_zero.mp he).resolve_left ht.ne'
    obtain ⟨g,hg,hs⟩ := positive_margin hd hn
    exact ⟨g,hg,A,ha,hc,hs⟩
  · rintro ⟨g,hg,A,ha,_,hs⟩
    exact ⟨A,ha,(retrieves_iff_nonsingular ha).mpr (bilinear_nonsingular hg hs)⟩

abbrev Data (d m : ℕ) := (Fin m → Space d) × ℝ

def readRows (x : Data d m) : Family ℝ d m := fun i => decode d (x.1 i)

theorem readRows_continuous (i : Fin m) :
    Continuous (fun x : Data d m => readRows x i) :=
  (decode d).continuous_of_finiteDimensional.comp ((continuous_apply i).comp continuous_fst)

def parameters (d m : ℕ) : Set (Data d m) :=
  Metric.closedBall 0 1 ∩ {x | Contractive (readRows x) ∧ BilinearGain (readRows x) x.2}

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
    exact (((readRows_continuous j).matrix_mul continuous_const).matrix_trace).pow 2
  · unfold BilinearGain
    rw [Set.ofPred_forall]
    apply isClosed_iInter
    intro u
    rw [Set.ofPred_forall]
    apply isClosed_iInter
    intro v
    apply isClosed_le ((continuous_snd.mul continuous_const).mul continuous_const)
    apply continuous_finsetSum
    intro j _
    exact (continuous_const.dotProduct ((readRows_continuous j).matrix_mulVec continuous_const)).pow 2

theorem zero_parameters : (0 : Data d m) ∈ parameters d m := by
  refine ⟨by simp [Metric.mem_closedBall],?_,?_⟩
  · intro H hh
    simpa [energy,readRows] using frob_nonneg hh
  · intro u v
    simp [readRows]

theorem attainable_le_one (hd : 0 < d) {g : ℝ} (hg : Attainable d m g) : g ≤ 1 := by
  obtain ⟨A,ha,hc,hs⟩ := hg
  let u := e (⟨0,hd⟩ : Fin d)
  have hh : u ⬝ᵥ u = 1 := by simp [u,e]
  have ht := hc (lift u) (lift_hermitian _)
  rw [frob,trace_two_lifts,hh,one_pow] at ht
  change (∑ i, linearMeasurement A (lift u) i ^ 2) ≤ 1 at ht
  rw [linearMeasurement_lift] at ht
  have he := hs u u
  rw [hh,mul_one,mul_one] at he
  exact he.trans (by simpa only [quad,star_trivial] using ht)

theorem attainable_parameters (hd : 0 < d) {g : ℝ} (hp : 0 ≤ g)
    (hg : Attainable d m g) : ∃ x ∈ parameters d m, x.2 = g := by
  have hu := attainable_le_one hd hg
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

/-- The maximization is taken over all symmetric ambient contractions. -/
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
    ∃ g, IsGreatest {g | Attainable d m g} g ∧ (0 < g ↔ Feasible ℝ d m) := by
  obtain ⟨g,hg⟩ := maximum_exists hd m
  refine ⟨g,hg,?_⟩
  rw [feasible_iff_positive hd]
  exact ⟨fun hp => ⟨g,hp,hg.1⟩,fun ⟨_,hp,hs⟩ => hp.trans_le (hg.2 hs)⟩

end FR11.RealStability
