module

public import TR31.GeometryBound
public import TR31.Jacobian
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Dimension profiles of secants

Restricting the generic matrix to any chosen set of summands preserves its generic
rank for that number of summands. This puts all selected tangent spaces over a single
field, so the dimension formula for sums of subspaces gives a discrete concavity inequality.
-/

@[expose] public section
noncomputable section
namespace TR31
open MvPolynomial
open scoped ENat

/-- Generic rank of the Jacobian of the sum of s decomposable tensors. -/
def secRank (p N s : ℕ) : ℕ := (genericJacobian (pluckerSum p N s)).rank

/-- The original affine Krull dimension equals the generic Jacobian rank. -/
theorem secantDim_eq_secRank (p N s : ℕ) :
    secantDim p N s = secRank p N s := by
  rw [secantDim_eq_trdeg, trdeg_eq_rank, secRank]

/-- The dimension is also realized by the matrix of first derivatives at some
complex point, and dominates the rank at every complex point. -/
theorem secantDim_isGreatest (p N s : ℕ) :
    ∃ x : Param p N s → ℂ, secantDim p N s = (tangentMatrix x).rank ∧
      ∀ y : Param p N s → ℂ, (tangentMatrix y).rank ≤ (tangentMatrix x).rank := by
  obtain ⟨x, hx⟩ := exists_rank_jacobianAt_eq (pluckerSum p N s)
  refine ⟨x, ?_, fun y ↦ ?_⟩
  · rw [secantDim_eq_secRank, secRank, ← hx, jacobianAt_pluckerSum]
  · rw [← jacobianAt_pluckerSum, ← jacobianAt_pluckerSum, hx]
    exact rank_jacobianAt_le _ y

section Selection

variable {p N a b c t : ℕ}

/-- Reindex the summands, keeping the row and column positions of each matrix. -/
def selectParam (p N : ℕ) (f : Fin a → Fin t) : Param p N a → Param p N t :=
  Prod.map f id

/-- A selection of entire Jacobian column blocks is the smaller polynomial matrix
with renamed variables. This identity already holds before extending to the field. -/
theorem jacobian_selectParam (p N : ℕ) (f : Fin a → Fin t) :
    (jacobian (pluckerSum p N t)).submatrix id (selectParam p N f) =
      (jacobian (pluckerSum p N a)).map (rename (selectParam p N f)).toRingHom := by
  rw [jacobian_pluckerSum, jacobian_pluckerSum, map_tangentMatrix]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Function.comp_def, rename_X]
  rfl

/-- Every injective selection of a summands has precisely the rank of an a-fold secant. -/
theorem secRank_selectParam (p N : ℕ) {f : Fin a → Fin t} (hf : Function.Injective f) :
    ((genericJacobian (pluckerSum p N t)).submatrix id (selectParam p N f)).rank =
      secRank p N a := by
  let P (s : ℕ) := MvPolynomial (Param p N s) ℂ
  let g (s : ℕ) := algebraMap (P s) (FractionRing (P s))
  let h := (g t).comp (rename (R := ℂ) (selectParam p N f)).toRingHom
  have hinj : Function.Injective (selectParam p N f) :=
    fun _ _ hxy ↦ Prod.ext (hf (congrArg Prod.fst hxy)) (congrArg (@Prod.snd (Fin t) _) hxy)
  have hh : Function.Injective h :=
    (IsFractionRing.injective _ _).comp (rename_injective _ hinj)
  rw [genericJacobian, Matrix.submatrix_map, jacobian_selectParam]
  let M := jacobian (pluckerSum p N a)
  change (M.map h).rank = (M.map (g a)).rank
  exact le_antisymm (rank_map_le_of_injective M h (g a) (IsFractionRing.injective _ _))
    (rank_map_le_of_injective M (g a) h hh)

/-- Submodularity for two covers of a list of generic tangent spaces. The first two
injections cover the summands, and the third picks common summands. -/
theorem secRank_cover (p N : ℕ) {f : Fin a → Fin t} {g : Fin b → Fin t} {h : Fin c → Fin t}
    (hf : Function.Injective f) (hg : Function.Injective g) (hh : Function.Injective h)
    (hcover : ∀ i, i ∈ Set.range f ∨ i ∈ Set.range g)
    (hcommon : ∀ j, h j ∈ Set.range f ∧ h j ∈ Set.range g) :
    secRank p N t + secRank p N c ≤ secRank p N a + secRank p N b := by
  let K := FractionRing (MvPolynomial (Param p N t) ℂ)
  let M := genericJacobian (pluckerSum p N t)
  let U {s : ℕ} (u : Fin s → Fin t) :=
    Submodule.span K (Set.range (M.submatrix id (selectParam p N u)).col)
  have dimU {s : ℕ} {u : Fin s → Fin t} (hu : Function.Injective u) :
      Module.finrank K (U u) = secRank p N s :=
    (M.submatrix id (selectParam p N u)).finrank_span_range_col.trans (secRank_selectParam p N hu)
  have memU {s : ℕ} {u : Fin s → Fin t} {i : Fin t} (hi : i ∈ Set.range u)
      (z : Fin N × Fin p) : M.col (i, z) ∈ U u := by
    obtain ⟨j, rfl⟩ := hi
    exact Submodule.subset_span ⟨(j, z), rfl⟩
  have hsup : Submodule.span K (Set.range M.col) ≤ U f ⊔ U g := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨i,z⟩, rfl⟩
    rcases hcover i with hi | hi
    · exact Submodule.mem_sup_left (memU hi z)
    · exact Submodule.mem_sup_right (memU hi z)
  have hinf : U h ≤ U f ⊓ U g := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨j,z⟩, rfl⟩
    exact ⟨memU (hcommon j).1 z, memU (hcommon j).2 z⟩
  have he := Submodule.finrank_sup_add_finrank_inf_eq (U f) (U g)
  rw [dimU hf, dimU hg] at he
  have hle := Nat.add_le_add (Submodule.finrank_mono hsup) (Submodule.finrank_mono hinf)
  rw [M.finrank_span_range_col, dimU hh, he] at hle
  exact hle

end Selection

theorem secRank_mono (p N : ℕ) : Monotone (secRank p N) := by
  intro a b hab
  rw [← secRank_selectParam p N (Fin.castLE_injective hab)]
  exact Matrix.rank_submatrix_le _ _ _

@[simp] theorem secRank_zero (p N : ℕ) : secRank p N 0 = 0 := by
  have h := (genericJacobian (pluckerSum p N 0)).rank_le_card_width
  simpa [Param, secRank] using h

theorem secRank_le_ambient (p N s : ℕ) : secRank p N s ≤ N.choose p := by
  rw [← rows_card, secRank]
  exact Matrix.rank_le_card_height _

theorem secRank_le_add (p N a b : ℕ) :
    secRank p N (a + b) ≤ secRank p N a + secRank p N b := by
  have h := secRank_cover p N (Fin.castAdd_injective a b) (Fin.natAdd_injective b a)
    (h := Fin.elim0) (fun i ↦ Fin.elim0 i)
    (fun i ↦ Fin.addCases (fun j ↦ Or.inl ⟨j,rfl⟩) (fun j ↦ Or.inr ⟨j,rfl⟩) i)
    (fun i ↦ Fin.elim0 i)
  simpa using h

/-- The extra dimension contributed by one more summand never increases. -/
theorem secRank_concave (p N s : ℕ) :
    secRank p N (s + 2) + secRank p N s ≤
      secRank p N (s + 1) + secRank p N (s + 1) := by
  apply secRank_cover p N (Fin.castSucc_injective (s + 1)) (Fin.succ_injective (s + 1))
    ((Fin.succ_injective (s + 1)).comp (Fin.castSucc_injective s))
  · exact Fin.cases (.inl ⟨0, rfl⟩) (fun j ↦ .inr ⟨j, rfl⟩)
  · intro j
    exact ⟨⟨j.succ, (Fin.succ_castSucc j).symm⟩, ⟨j.castSucc, rfl⟩⟩

theorem secRank_one (p N : ℕ) (hp : 0 < p) (hn : p ≤ N) :
    secRank p N 1 = p * (N - p) + 1 :=
  genericJacobian_pluckerSum_one p N hp hn

theorem secRank_le_expected (p N s : ℕ) (hp : 0 < p) (hn : p ≤ N) :
    secRank p N s ≤ expectedDim p N s :=
  genericJacobian_pluckerSum_rank_le p N s hp hn

theorem secantDim_le_expected (p N s : ℕ) (hp : 0 < p) (hn : p ≤ N) :
    secantDim p N s ≤ expectedDim p N s := by
  rw [secantDim_eq_secRank]
  exact_mod_cast secRank_le_expected p N s hp hn

/-- Subcritical nondefectivity propagates downwards by subadditivity. -/
theorem secRank_le_mul (p N s d : ℕ) (h1 : secRank p N 1 ≤ d) :
    secRank p N s ≤ s * d := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Nat.succ_mul]
    exact (secRank_le_add p N s 1).trans (Nat.add_le_add ih h1)

theorem secRank_of_independent (p N d m : ℕ)
    (h1 : secRank p N 1 ≤ d) (hm : m * d ≤ secRank p N m)
    {s : ℕ} (hs : s ≤ m) : secRank p N s = s * d := by
  refine le_antisymm (secRank_le_mul _ _ _ _ h1) ?_
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hs
  rw [Nat.add_mul] at hm
  have h := hm.trans (secRank_le_add p N s k)
  have hk := secRank_le_mul p N k d h1
  omega

theorem secRank_of_filling (p N m : ℕ) (hm : N.choose p ≤ secRank p N m)
    {s : ℕ} (hs : m ≤ s) : secRank p N s = N.choose p :=
  le_antisymm (secRank_le_ambient _ _ _) (hm.trans (secRank_mono p N hs))

/-- It suffices to exhibit maximal ranks at two consecutive endpoints. -/
theorem of_endpoints (p N m : ℕ)
    (h1 : secRank p N 1 ≤ p * (N - p) + 1)
    (hm : m * (p * (N - p) + 1) ≤ secRank p N m)
    (hs : N.choose p ≤ secRank p N (m + 1))
    (s : ℕ) : secRank p N s = expectedDim p N s := by
  unfold expectedDim
  refine le_antisymm (le_min (secRank_le_ambient _ _ _) (secRank_le_mul _ _ _ _ h1)) ?_
  rcases le_or_gt s m with h | h
  · rw [secRank_of_independent p N _ _ h1 hm h]
    exact min_le_right _ _
  · rw [secRank_of_filling p N _ hs h]
    exact min_le_left _ _

/-- Floor of the ambient dimension divided by one affine tangent dimension. -/
def criticalLow (p N : ℕ) := N.choose p / (p * (N - p) + 1)

/-- Ceiling of the same ratio, written using natural number division. -/
def criticalHigh (p N : ℕ) := (N.choose p + p * (N - p)) / (p * (N - p) + 1)

theorem criticalHigh_le (p N : ℕ) : criticalHigh p N ≤ criticalLow p N + 1 := by
  let M := N.choose p
  let k := p * (N - p)
  have hd : 0 < k + 1 := Nat.succ_pos _
  have h := (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self (M / (k + 1)))
  change M < (M / (k + 1) + 1) * (k + 1) at h
  change (M + k) / (k + 1) ≤ M / (k + 1) + 1
  apply Nat.le_of_lt_succ
  rw [Nat.div_lt_iff_lt_mul hd, Nat.succ_mul]
  omega

/-- The two critical ranks suffice, including the divisible case when they coincide. -/
theorem of_critical (p N : ℕ) (hp : 0 < p) (hn : p ≤ N)
    (hlo : criticalLow p N * (p * (N - p) + 1) ≤ secRank p N (criticalLow p N))
    (hhi : N.choose p ≤ secRank p N (criticalHigh p N))
    (s : ℕ) : secRank p N s = expectedDim p N s :=
  of_endpoints p N _ (secRank_one p N hp hn).le hlo
    (hhi.trans (secRank_mono p N (criticalHigh_le p N))) s

/-- Geometric version of the two-rank reduction, in terms of the original secant varieties. -/
theorem secantDim_of_critical (p N : ℕ) (hp : 0 < p) (hn : p ≤ N)
    (hlo : secantDim p N (criticalLow p N) = criticalLow p N * (p * (N - p) + 1 : ℕ))
    (hhi : secantDim p N (criticalHigh p N) = N.choose p)
    (s : ℕ) : secantDim p N s = expectedDim p N s := by
  rw [secantDim_eq_secRank] at hlo hhi ⊢
  have hl : secRank p N (criticalLow p N) = criticalLow p N * (p * (N - p) + 1) := by
    exact_mod_cast hlo
  have hh : secRank p N (criticalHigh p N) = N.choose p := by exact_mod_cast hhi
  exact_mod_cast of_critical p N hp hn hl.ge hh.ge s

end TR31
