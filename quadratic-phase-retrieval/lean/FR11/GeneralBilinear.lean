module

public import FR11.GeneralRealSharp

/-!
# The normalized bilinear minimax problem

With the ambient contraction imposed, the same cardinality is necessary
and sufficient to achieve the squared bilinear margin (1 - 2/d)/2.
The lower bound uses only tests on orthogonal input pairs.
-/

@[expose] public section
noncomputable section

open Matrix
namespace FR11.RealStability

open Stability (Extremes extrema)

variable {d m : ℕ} {A : Family ℝ d m}

def BilinearGain (A : Family ℝ d m) (g : ℝ) : Prop :=
  ∀ u v : Fin d → ℝ, g * (u ⬝ᵥ u) * (v ⬝ᵥ v) ≤ ∑ j, (u ⬝ᵥ (A j *ᵥ v)) ^ 2

theorem trace_two_lifts (x y : Fin d → ℝ) : trace (lift x * lift y) = (x ⬝ᵥ y)^2 := by
  rw [lift,lift,vecMulVec_mul_vecMulVec,vecMulVec_smul,trace_smul,trace_vecMulVec]
  simp [sq]

theorem metric (x y : Fin d → ℝ) :
    ((x+y) ⬝ᵥ (x+y)) * ((x-y) ⬝ᵥ (x-y)) =
      2 * frob (lift x - lift y) - (trace (lift x - lift y))^2 := by
  rw [frob,sub_mul,mul_sub,mul_sub,trace_sub,trace_sub,trace_sub,trace_two_lifts,
    trace_two_lifts,trace_two_lifts,trace_two_lifts,trace_sub]
  simp only [lift,trace_vecMulVec,star_trivial,add_dotProduct,sub_dotProduct,
    dotProduct_sub,dotProduct_add,dotProduct_comm y x]
  ring

theorem energy_metric (ha : ∀ i, (A i).IsHermitian) (x y : Fin d → ℝ) :
    energy A (lift x - lift y) = ∑ j, ((x+y) ⬝ᵥ (A j *ᵥ (x-y))) ^ 2 := by
  change (∑ j, linearMeasurement A (lift x - lift y) j ^ 2) = _
  rw [map_sub,linearMeasurement_lift,linearMeasurement_lift]
  simp only [Pi.sub_apply,polarization ha]

theorem bilinear_iff (ha : ∀ i, (A i).IsHermitian) (g : ℝ) :
    BilinearGain A g ↔ ∀ H ∈ differenceCone ℝ d,
      g * (2 * frob H - (trace H)^2) ≤ energy A H := by
  constructor
  · rintro h H ⟨x,y,rfl⟩
    rw [← metric,energy_metric ha,← mul_assoc]
    exact h _ _
  · intro h u v
    let x := (1/2 : ℝ) • (u+v)
    let y := (1/2 : ℝ) • (u-v)
    have hx : x+y = u := by funext i; simp [x,y];ring
    have hy : x-y = v := by funext i; simp [x,y];ring
    have he := h (lift x-lift y) ⟨_,_,rfl⟩
    rwa [← metric,energy_metric ha,hx,hy,← mul_assoc] at he

theorem Saturated.bilinear (h : Saturated A) (hd : 2 ≤ d) :
    BilinearGain A ((1-2/(d:ℝ))/2) := by
  apply (bilinear_iff h.herm _).mpr
  intro H he
  have hp : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hg : 0 ≤ (1-2/(d:ℝ))/2 := div_nonneg
    (sub_nonneg.mpr ((div_le_one (by linarith)).mpr hp)) (by norm_num)
  exact (mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg _)) hg).trans
    (by linarith [h.stable H he])

def pairDiff (i j : Fin d) : Fin d → ℝ := Pi.single i 1 + Pi.single j (-1)

theorem pairDiff_cone (U : unitaryGroup (Fin d) ℝ) (i j : Fin d) :
    rotate U (pairDiff i j) ∈ differenceCone ℝ d := by
  have hd : diagonal (pairDiff i j) =
      Matrix.single i i (1 : ℝ) + Matrix.single j j (-1) := by
    rw [← diagonal_single,← diagonal_single,diagonal_add]
    rfl
  obtain ⟨u,v,he⟩ := Three.two_entries (𝕜 := ℝ) i j (a := 1) (b := -1) (by norm_num)
  rw [rotate,hd.trans he,Unitary.conjStarAlgAut_apply,mul_sub,sub_mul]
  refine ⟨U *ᵥ u,U *ᵥ v,?_⟩
  simp only [lift,mul_vecMulVec,vecMulVec_mul,star_eq_conjTranspose,star_mulVec]

theorem pairDiff_trace (U : unitaryGroup (Fin d) ℝ) (i j : Fin d) :
    trace (rotate U (pairDiff i j)) = 0 := by
  rw [rotate,Unitary.conjStarAlgAut_apply,trace_mul_cycle,Unitary.coe_star_mul_self,
    one_mul,trace_diagonal]
  simp [pairDiff,Pi.single_apply,Finset.sum_add_distrib]

theorem pairDiff_inner (f : Fin d → ℝ) (i j : Fin d) :
    (∑ k, f k * pairDiff i j k) = f i - f j := by
  simp [pairDiff,Pi.single_apply,mul_add,mul_ite,Finset.sum_add_distrib,sub_eq_add_neg]

theorem pairDiff_frob (U : unitaryGroup (Fin d) ℝ) {i j : Fin d} (hne : i ≠ j) :
    frob (rotate U (pairDiff i j)) = 2 := by
  rw [frob,rotate_trace,pairDiff_inner]
  norm_num [pairDiff,Pi.single_apply,hne,Ne.symm hne]

theorem centered_constraint (ha : ∀ i, (A i).IsHermitian) (hc : Contractive A)
    {g : ℝ} (hs : BilinearGain A g) {X : Mat d} (hx : X.IsHermitian)
    (hk : linearMeasurement A X = 0) {i j : Fin d} (he : Extremes hx.eigenvalues i j) (t : ℝ) :
    4*g*t^2 + 2*t*(hx.eigenvalues i-hx.eigenvalues j) - 2*t^2 ≤
      ∑ k, hx.eigenvalues k * hx.eigenvalues k := by
  let f := hx.eigenvalues
  let U := hx.eigenvectorUnitary
  let H := rotate U (pairDiff i j)
  have hX : X = rotate U f := spectral X hx
  have hcone : H ∈ differenceCone ℝ d := pairDiff_cone _ _ _
  have hh := differenceCone_hermitian hcone
  have h1 : frob H = 2 := pairDiff_frob U he.ne
  have h2 : trace (X * H) = f i - f j := by
    rw [hX,rotate_trace,pairDiff_inner]
  have h3 : frob X = ∑ k, f k * f k := by
    rw [frob,hX,rotate_trace]
  have h4 := hc (X - t • H) (hx.sub (hh.smul (IsSelfAdjoint.all _)))
  rw [energy_sub hk,frob_sub,h1,h2,h3] at h4
  have h5 := mul_le_mul_of_nonneg_left ((bilinear_iff ha g).mp hs H hcone) (sq_nonneg t)
  rw [h1, pairDiff_trace] at h5
  change 4*g*t^2 + 2*t*(f i - f j) - 2*t^2 ≤ ∑ k, f k * f k
  linear_combination h4 + h5

theorem centered_limit {f : Fin d → ℝ} {i j : Fin d} (he : Extremes f i j)
    (ht : ∑ k, f k = 0) :
    (∑ k, f k * f k) + d/4*(f i + f j)^2 ≤ d/4*(f i-f j)^2 := by
  have hn : 0 ≤ ∑ k, (f i-f k) * (f k-f j) :=
    Finset.sum_nonneg (fun k _ => mul_nonneg (sub_nonneg.mpr (he.upper k))
      (sub_nonneg.mpr (he.lower k)))
  linear_combination hn - Stability.variance_balance ht i j

theorem centered_identity {D : ℝ} (hd : 0 < D) (a b : ℝ) :
    let t := D / 4 * (a-b)
    4*((1-2/D)/2)*t^2 + 2*t*(a-b) - 2*t^2 = D/4*(a-b)^2 := by
  dsimp only
  field_simp
  ring

theorem bilinear_rigid (ha : ∀ i, (A i).IsHermitian) (hc : Contractive A)
    (hs : BilinearGain A ((1-2/(d:ℝ))/2)) : Rigid A := by
  intro X hx ht hk hn
  have hz : ∑ i, hx.eigenvalues i = 0 := hx.trace_eq_sum_eigenvalues.symm.trans ht
  obtain ⟨i,j,he⟩ := extrema hz (mt hx.eigenvalues_eq_zero_iff.mp hn)
  let f := hx.eigenvalues
  have hd : (0 : ℝ) < d := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
  have h1 := centered_constraint ha hc hs hx hk he (d/4*(f i-f j))
  rw [centered_identity hd] at h1
  have h2 := centered_limit he hz
  have h3 : (d:ℝ)/4 * (f i + f j)^2 ≤ 0 := by
    have h := h2.trans h1
    simpa using h
  have h4 : (d:ℝ)/2 * (f i ^ 2 + f j ^ 2) ≤ ∑ k, f k * f k := by
    change (d:ℝ)/4 * (f i-f j)^2 ≤ ∑ k, f k * f k at h1
    linear_combination h1+h3
  have hr := he.rigid hz h4
  let a := hx.eigenvalues i ^ 2
  let D : Mat d := diagonal hx.eigenvalues
  have hD : D * D = a • (1 : Mat d) := by
    unfold D
    rw [diagonal_mul_diagonal]
    ext k l
    by_cases h : k = l
    · subst l
      simp only [diagonal_apply_eq,← sq,hr k,Matrix.smul_apply,Matrix.one_apply_eq,
        smul_eq_mul,mul_one,a]
    · simp [diagonal_apply_ne _ h,Matrix.one_apply_ne h]
  refine ⟨a,sq_pos_of_pos he.pos,?_⟩
  conv_lhs => rw [spectral X hx,rotate,← map_mul,hD,map_smul,map_one]

/-- Fewer than ambient dimension minus one measurements imply a universal
upper bound for the bilinear objective. -/
theorem bilinear_upper (ha : ∀ i, (A i).IsHermitian) (hc : Contractive A)
    (hm : m + 1 < ambient d) {g : ℝ} (hs : BilinearGain A g) :
    g ≤ (1-2/(d:ℝ))/2 := by
  have hp : 0 < Module.finrank ℝ (Traceless A) := by
    have := augmented_nullity A
    omega
  let _ := Module.finrank_pos_iff.mp hp
  obtain ⟨x,hn⟩ := exists_ne (0 : Traceless A)
  have hx : (represent A x).IsHermitian := decode_hermitian _
  have hz : ∑ i, hx.eigenvalues i = 0 := hx.trace_eq_sum_eigenvalues.symm.trans (traceless x)
  have hk : linearMeasurement A (represent A x) = 0 :=
    congrArg Prod.snd (LinearMap.mem_ker.mp x.property)
  obtain ⟨i,j,he⟩ := extrema hz (mt hx.eigenvalues_eq_zero_iff.mp (represent_ne hn))
  let f := hx.eigenvalues
  have hd : (0 : ℝ) < d := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
  let t := (d:ℝ)/4 * (f i-f j)
  have ht : 0 < t := mul_pos (by positivity) (sub_pos.mpr (he.neg.trans he.pos))
  have h1 := centered_constraint ha hc hs hx hk he t
  have h2 := centered_limit he hz
  have h3 := (le_add_of_nonneg_right
    (mul_nonneg (show (0:ℝ) ≤ d/4 by positivity) (sq_nonneg (f i+f j)))).trans h2
  have hh := h1.trans h3
  rw [← centered_identity hd] at hh
  apply (mul_le_mul_iff_left₀ (show 0 < 4*t^2 by positivity)).mp
  change 4*g*t^2 + 2*t*(f i-f j) - 2*t^2 ≤
    4*((1-2/(d:ℝ))/2)*t^2 + 2*t*(f i-f j) - 2*t^2 at hh
  linear_combination hh

def Attainable (d m : ℕ) (g : ℝ) : Prop :=
  ∃ A : Family ℝ d m, (∀ j, (A j).IsHermitian) ∧ Contractive A ∧ BilinearGain A g

theorem bilinear_iff_count (hd : 2 ≤ d) :
    Attainable d m ((1-2/(d:ℝ))/2) ↔ stableCount d ≤ m := by
  have hp : 0 < d := by omega
  constructor
  · rintro ⟨A,ha,hc,hs⟩
    exact (bilinear_rigid ha hc hs).count hp
  · intro hm
    obtain ⟨A,h⟩ := (saturated_iff hp).mpr hm
    exact ⟨A,h.herm,h.contraction,h.bilinear hd⟩

theorem bilinear_optimal (hd : 2 ≤ d) (hl : stableCount d ≤ m) (hu : m+1 < ambient d) :
    IsGreatest {g | Attainable d m g} ((1-2/(d:ℝ))/2) := by
  refine ⟨(bilinear_iff_count hd).mpr hl,?_⟩
  rintro g ⟨A,ha,hc,hs⟩
  exact bilinear_upper ha hc hu hs

theorem bilinear_half_upper (hd : 2 ≤ d) {g : ℝ} (h : Attainable d m g) : g ≤ 1 / 2 := by
  obtain ⟨A,ha,hc,hs⟩ := h
  let i : Fin d := ⟨0,by omega⟩
  let j : Fin d := ⟨1,by omega⟩
  have hn : i ≠ j := by simp [i,j]
  let U : unitaryGroup (Fin d) ℝ := 1
  have he := pairDiff_cone U i j
  have h1 := (bilinear_iff ha g).mp hs _ he
  have h2 := h1.trans (hc _ (differenceCone_hermitian he))
  rw [pairDiff_frob U hn,pairDiff_trace] at h2
  linarith

theorem attainable_mono {g : ℝ} (h : Attainable d m g) {n : ℕ} (hn : m ≤ n) :
    Attainable d n g := by
  induction hn with
  | refl => exact h
  | @step k _ ih =>
    obtain ⟨B,hh,hc,hs⟩ := ih
    let C : Family ℝ d (k+1) := Fin.cons (α := fun _ => Mat d) 0 B
    have he (H : Mat d) : energy C H = energy B H := by
      simp [energy,C,Fin.sum_univ_succ]
    refine ⟨C,?_,fun H hH => (he H).le.trans (hc H hH),?_⟩
    · intro j
      cases j using Fin.cases with
      | zero => exact isHermitian_zero
      | succ j => exact hh j
    · intro u v
      simpa [C,Fin.sum_univ_succ] using hs u v

theorem bilinear_half (hd : 2 ≤ d) : Attainable d (ambient d - 1) (1/2) := by
  let G : Family ℝ d 0 := Fin.elim0
  have hg : Spin G := ⟨⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩,
    fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  obtain ⟨A,ha,he⟩ := (hg.rows_ortho (by omega)).complement
  refine ⟨A,ha.herm,ha.contractive, (bilinear_iff ha.herm _).mpr ?_⟩
  intro H hH
  have hh := he H (differenceCone_hermitian hH)
  rw [Spin.rows_energy,Fin.sum_univ_zero,add_zero] at hh
  have h2 : (2:ℝ) ≤ d := by exact_mod_cast hd
  linarith [div_le_div_of_nonneg_left (sq_nonneg (trace H)) (show (0:ℝ)<2 by norm_num) h2]

def profile (d m : ℕ) :=
  if m+1 < ambient d then (1-2/(d:ℝ))/2 else (1:ℝ)/2

/-- Exact normalized bilinear optimum for every count from stableCount upward. -/
theorem profile_optimal (hd : 2 ≤ d) (hm : stableCount d ≤ m) :
    IsGreatest {g | Attainable d m g} (profile d m) := by
  unfold profile
  split
  · exact bilinear_optimal hd hm (by assumption)
  · exact ⟨attainable_mono (bilinear_half hd) (by omega),fun _ h => bilinear_half_upper hd h⟩

theorem count_seven : stableCount 7 = 27 := by
  rw [stableCount,generatorCount,ite_eq_right (by decide),ambient]

theorem count_eight : stableCount 8 = 30 := by
  have hk : Nat.factorization 8 2 = 3 := by
    change ((2:ℕ)^3).factorization 2 = 3
    rw [Nat.Prime.factorization_pow Nat.prime_two,Finsupp.single_eq_same]
  rw [stableCount,generatorCount,ite_eq_left (by decide),hk]
  rfl

end FR11.RealStability
