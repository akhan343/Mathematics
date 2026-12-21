module
public import SP03.DiagonalBest
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! Real nearest values on each coordinate chamber persist as the datum
moves off the diagonal. The chamber may depend on the chosen subset. -/
@[expose] public section
noncomputable section
namespace SP03.Series
open Matrix Filter Topology Metric
open scoped Matrix.Norms.Frobenius
variable {m : ℕ} {S : Finset (Idx m)}

abbrev complexify (U : Mat m ℝ) := Complex.ofRealHom.mapMatrix U

theorem independent_real {Z : Mat m ℝ} {P : Mat m ℝ → Prop}
    (v : ∀ᶠ U in 𝓝 Z, P U) :
    ∃ U, AlgebraicIndependent ℚ (flat (complexify U)) ∧ P U := by
  classical
  have : Countable (MvPolynomial (Entry m) ℚ) :=
    (AddMonoidAlgebra.coeff_injective (R:=ℚ) (M:=Entry m →₀ ℕ)).countable
  let B := {p : MvPolynomial (Entry m) ℚ // p ≠ 0}
  let q (p : B) := MvPolynomial.map (algebraMap ℚ ℂ) p.val
  let E (p : B) := {V : Mat m ℝ | MvPolynomial.eval (flat (complexify V)) (q p) ≠ 0}
  have o (p : B) : IsOpen (E p) := by
    have c : Continuous fun V : Mat m ℝ => flat (complexify V) :=
      continuous_pi fun i => Complex.continuous_ofReal.comp (continuous_apply_apply i.1 i.2)
    exact isOpen_ne_fun ((MvPolynomial.continuous_eval (q p)).comp c) continuous_const
  have w (p : B) : Dense (E p) := by
    rw [dense_iff_inter_open]
    rintro T t ⟨Y,y⟩
    have n : q p ≠ 0 := (map_ne_zero_iff _ (MvPolynomial.map_injective _ (algebraMap ℚ ℂ).injective)).mpr p.property
    obtain ⟨X,x,z⟩ := real_open (Z:=Y) (p:=fun V => V ∈ T)
      (t.mem_nhds y) (q:=fun u => MvPolynomial.eval u (q p) ≠ 0) ⟨_,n,fun _ => id⟩
    exact ⟨X,x,z⟩
  let : BaireSpace (Mat m ℝ) := inferInstanceAs (BaireSpace (Idx m → Idx m → ℝ))
  obtain ⟨U,h,g⟩ := (dense_iInter_of_isOpen o w).inter_nhds_nonempty v
  refine ⟨U, algebraicIndependent_iff.mpr fun p e => ?_, g⟩
  by_contra n
  have l := Set.mem_iInter.mp h (⟨p,n⟩ : B)
  apply l
  simpa only [q,MvPolynomial.eval_map,MvPolynomial.aeval_def] using e

def admissible (S : Finset (Idx m)) := ∀ i, Sum.inl i ∈ S → Sum.inr i ∉ S

theorem keep_cone (a : admissible S) (d : Idx m → ℝ) :
    keep S d ∈ realCone m S.card := by
  classical
  have e : (keep S d)ᵀ = keep S d := diagonal_transpose _
  have f : keep S d * std m ℝ * keep S d = 0 := by
    ext i j
    by_cases b : i ∈ S
    · by_cases c : j ∈ S
      · have w : std m ℝ i j=0 := by
          rcases i with i|i <;> rcases j with j|j <;>
            simp [std_blocks,Matrix.one_apply] <;> grind [admissible]
        simp [keep, Matrix.diagonal_mul,Matrix.mul_diagonal,w]
      · simp [keep, Matrix.mul_diagonal,c]
    · simp [keep, Matrix.diagonal_mul,Matrix.mul_diagonal,b]
  refine ⟨by rw [e,f],by rw [e,f],?_⟩
  unfold keep
  rw [rank_diagonal]
  let A := {i : Idx m // (if i ∈ S then d i else 0) ≠ 0}
  let g (i : A) : S := ⟨i.val,by
    by_contra n
    exact i.property (ite_eq_right n)⟩
  exact (Fintype.card_le_of_injective g (fun i j h => Subtype.ext (congrArg (fun z : S => z.val) h))).trans_eq
    (Fintype.card_coe _)

def mark (S : Finset (Idx m)) : Mat m ℝ := keep S (fun _ => 1)

theorem mark_rank (S : Finset (Idx m)) : (mark S).rank=S.card := by
  classical
  unfold mark keep
  rw [rank_diagonal]
  simp

def bestValue (r : ℕ) (U : Mat m ℝ) := (infDist U (realCone m r))^2

theorem attained_value {r : ℕ} {X : Mat m ℝ} (U : Mat m ℝ) (x : X ∈ realCone m r)
    (h : IsMinOn (value U) (realCone m r) X) : bestValue r U = value U X := by
  rw [bestValue, real_distance, dist_comm]
  congr 1
  refine le_antisymm (infDist_le_dist_of_mem x) ((le_infDist ⟨_,x⟩).mpr ?_)
  intro Y hy
  have l : value U X ≤ value U Y := h hy
  rw [real_distance, real_distance, dist_comm X, dist_comm Y] at l
  nlinarith [dist_nonneg (x:=U) (y:=X), dist_nonneg (x:=U) (y:=Y)]

theorem best_diagonal (a : admissible S) (d : Idx m → ℝ) (p : dominatesSelection S d) :
    bestValue S.card (Matrix.diagonal d) = dropped S d := by
  rw [← keep_value S d]
  apply attained_value _ (keep_cone a _)
  intro X h
  change value _ _ ≤ value _ _
  rw [keep_value]
  exact diag_distance_lower S d p X h.2.2

def realizesMinimum (r : ℕ) (U : Mat m ℝ) :=
  ∃ X : Centre (complexify U) r, value (complexify U) X.val = (bestValue r U:ℂ)

theorem minimum_near (a : admissible S) :
    ∀ᶠ U in 𝓝 (mark S), realizesMinimum S.card U := by
  have z : mark S ∈ realCone m S.card := keep_cone a _
  obtain ⟨ε,pos,h⟩ := Metric.eventually_nhds_iff.mp (rank_near (mark S))
  filter_upwards [ball_mem_nhds (mark S) (half_pos pos)] with V l
  obtain ⟨X,b,n,q⟩ := nearest_real z V
  have f := best_both b n
  have u : dist V (mark S) < ε/2 := mem_ball.mp l
  have j := h (y:=X) (by linarith [dist_triangle X V (mark S),dist_comm V (mark S)])
  rw [mark_rank] at j
  have g := (side_change Complex.ofRealHom V X).mpr f.1
  have t := (side_change Complex.ofRealHom Vᵀ Xᵀ).mpr f.2
  rw [real_flip,real_flip] at t
  have k : (complexify X).rank=S.card := by
    rw [complexify,RingHom.mapMatrix_apply,rank_map]
    exact le_antisymm b.2.2 j
  refine ⟨⟨_,⟨g,t⟩,k⟩,?_⟩
  rw [attained_value V b n]
  exact (value_change Complex.ofRealHom V X).symm

theorem chamber (a : admissible S) :
    ∃ V : Mat m ℝ, AlgebraicIndependent ℚ (flat (complexify V)) ∧
      bestValue S.card (Matrix.diagonal V.diag) = dropped S V.diag ∧
      ∀ᶠ U in 𝓝 (Matrix.diagonal V.diag), realizesMinimum S.card U := by
  have c : Continuous fun V : Mat m ℝ => Matrix.diagonal V.diag := by
    apply continuous_matrix
    intro i j
    simp only [diagonal_apply,diag_apply]
    split <;> fun_prop
  have e : Matrix.diagonal (mark S).diag=mark S := by simp [mark, keep]
  have v : ∀ᶠ V in 𝓝 (mark S), ∀ᶠ U in 𝓝 (Matrix.diagonal V.diag), realizesMinimum S.card U :=
    (c.tendsto (mark S)).eventually (show ∀ᶠ Z in 𝓝 (Matrix.diagonal (mark S).diag),
          ∀ᶠ U in 𝓝 Z, realizesMinimum S.card U by rw [e]; exact (minimum_near a).eventually_nhds)
  have d : ∀ᶠ V in 𝓝 (mark S), dominatesSelection S V.diag := by
    unfold dominatesSelection
    apply eventually_all.mpr
    intro i
    have h : Continuous fun V : Mat m ℝ => (V.diag i)^2 := by simp only [diag_apply]; fun_prop
    split
    · next g => exact (isOpen_lt continuous_const h).mem_nhds (by
        change 1/2 < ((mark S).diag i)^2
        norm_num [mark,keep,g])
    · next g => exact (isOpen_lt h continuous_const).mem_nhds (by
        change ((mark S).diag i)^2 < 1/2
        norm_num [mark,keep,g])
  obtain ⟨V,h,k,b⟩ := independent_real (d.and v)
  exact ⟨V,h,best_diagonal a _ k,b⟩

end SP03.Series
end
