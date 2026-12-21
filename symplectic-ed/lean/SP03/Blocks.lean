module
public import SP03.Shift
public import SP03.Elimination
public import SP03.RankOne

/-! Block sums and generic lower bounds in the original coordinates. -/
@[expose] public section
noncomputable section
namespace SP03
open Matrix Filter Topology
variable {m n : ℕ}

def mergeIdx (m n : ℕ) : Idx m ⊕ Idx n ≃ Idx (m+n) :=
  (Equiv.sumSumSumComm (Fin m) (Fin m) (Fin n) (Fin n)).trans
    (Equiv.sumCongr finSumFinEquiv finSumFinEquiv)

def block (A : ComplexMat m) (B : ComplexMat n) : ComplexMat (m+n) :=
  reindexRingEquiv ℂ (mergeIdx m n) (fromBlocks A 0 0 B)

theorem block_apply (A : ComplexMat m) (B : ComplexMat n) (i j : Idx m ⊕ Idx n) :
    block A B (mergeIdx m n i) (mergeIdx m n j) = fromBlocks A 0 0 B i j := by
  change fromBlocks A 0 0 B ((mergeIdx m n).symm _) ((mergeIdx m n).symm _) = _
  simp

theorem block_std (m n : ℕ) : block (std m ℂ) (std n ℂ) = std (m+n) ℂ := by
  ext i j
  obtain ⟨i,rfl⟩ := (mergeIdx m n).surjective i
  obtain ⟨j,rfl⟩ := (mergeIdx m n).surjective j
  rw [block_apply]
  rcases i with (i|i)|(i|i) <;> rcases j with (j|j)|(j|j) <;>
    simp [mergeIdx,Equiv.sumSumSumComm,std_blocks,Matrix.one_apply,Fin.ext_iff] <;> omega

theorem block_inj {A C : ComplexMat m} {B D : ComplexMat n} :
    block A B = block C D ↔ A = C ∧ B = D := by
  rw [block,block,(reindexRingEquiv _ _).injective.eq_iff,fromBlocks_inj]
  simp

theorem block_mul (A C : ComplexMat m) (B D : ComplexMat n) :
    block A B * block C D = block (A*C) (B*D) := by
  unfold block
  rw [← map_mul,fromBlocks_multiply]
  simp

theorem block_sub (A C : ComplexMat m) (B D : ComplexMat n) :
    block A B - block C D = block (A-C) (B-D) := by
  unfold block
  rw [← map_sub]
  simp [sub_eq_add_neg,fromBlocks_add,fromBlocks_neg]

theorem block_neg (A : ComplexMat m) (B : ComplexMat n) :
    -block A B = block (-A) (-B) := by
  unfold block
  rw [← map_neg,fromBlocks_neg]
  simp

theorem block_tr (A : ComplexMat m) (B : ComplexMat n) :
    (block A B)ᵀ = block Aᵀ Bᵀ := by
  change reindexRingEquiv ℂ (mergeIdx m n) (fromBlocks A 0 0 B)ᵀ = _
  rw [fromBlocks_transpose,transpose_zero,transpose_zero]
  rfl

theorem block_md (A : ComplexMat m) (B : ComplexMat n) (D : Derivation ℚ ℂ ℂ) :
    md D (block A B) = block (md D A) (md D B) := by
  change reindexRingEquiv ℂ (mergeIdx m n) ((fromBlocks A 0 0 B).map D) = _
  rw [fromBlocks_map,Matrix.map_zero D (map_zero D),Matrix.map_zero D (map_zero D)]
  rfl

theorem block_critical {U X : ComplexMat m} {V Y : ComplexMat n}
    (u : critical U X) (v : critical V Y) :
    critical (block U V) (block X Y) := by
  obtain ⟨sp,s⟩ := polynomial_system.mp u
  obtain ⟨t,q⟩ := polynomial_system.mp v
  rw [polynomial_system,Sp,skew,residual,← block_std,block_sub,block_tr,block_tr,
    block_mul,block_mul,block_mul,block_mul,block_tr,block_neg,block_inj,block_inj]
  exact ⟨⟨sp,t⟩,s,q⟩

theorem block_shift {U X : ComplexMat m} {V Y : ComplexMat n}
    {D : Derivation ℚ ℂ ℂ} (a : ShiftAt U X D) (b : ShiftAt V Y D) :
    ShiftAt (block U V) (block X Y) D := by
  rw [ShiftAt,block_md,block_md,a.1,b.1,a.2,b.2,← block_std,block_mul,block_mul]
  simp [block,fromBlocks_zero]

theorem OnOpen.pull {σ τ : Type} (i : σ → τ) (inj : Function.Injective i)
    {P : (σ → ℂ) → Prop} (h : OnOpen P) : OnOpen fun v : τ → ℂ => P (v ∘ i) := by
  obtain ⟨p,hp,e⟩ := h
  refine ⟨MvPolynomial.rename i p,?_,fun v hv => e _ ?_⟩
  · exact (MvPolynomial.rename_injective i inj).ne hp |>.trans_eq (map_zero _)
  · rwa [MvPolynomial.eval_rename] at hv

theorem regular_lower {k : ℕ} (U : ComplexMat m) (X : Fin k → ComplexMat m)
    (inj : Function.Injective X) (crit : ∀ i, critical U (X i))
    (reg : ∀ i, RegularAt (fullSystem (flat U)) (flat (X i))) :
    k ≤ edDegree m := by
  let x i := flat (X i)
  have gap : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ i j, i ≠ j → r+r < dist (x i) (x j) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases eq : i = j
    · exact Eventually.of_forall fun _ ne => (ne eq).elim
    have pos : 0+0 < dist (x i) (x j) := by
      rw [zero_add]
      exact dist_pos.mpr fun e => eq (inj (congrArg matrixOf e))
    have a : ∀ᶠ r in 𝓝 (0:ℝ), r+r < dist (x i) (x j) :=
      (isOpen_lt (continuous_id.add continuous_id) continuous_const).mem_nhds pos
    exact (a.filter_mono nhdsWithin_le_nhds).mono fun _ e _ => e
  obtain ⟨r,hg,hr⟩ := (gap.and (eventually_mem_nhdsWithin)).exists
  refine symplectic_lower_bound (degree_spec m) (flat U) x (fun _ => r) (fun _ => hr)
    hg (fun i => (full_zero _ _).mpr (crit i)) ?_
  intro i
  have cs : ContDiff ℂ 1 (liftSystem (fullSystem (m:=m))) :=
    contDiff_fst.prodMk (full_smooth m)
  have a := cs.hasStrictFDerivAt (x:=(flat U,x i)) one_ne_zero
  exact ⟨_,a,lift_surj (F:=fullSystem) a.hasFDerivAt (reg i)⟩

theorem supermultiplicative (m n : ℕ) : edDegree m * edDegree n ≤ edDegree (m+n) := by
  have h1 := OnOpen.pull (Sum.inl : Entry m → Entry m ⊕ Entry n) Sum.inl_injective
    (generic_iff_open.mp (degree_spec m))
  have h2 := OnOpen.pull (Sum.inr : Entry n → Entry m ⊕ Entry n) Sum.inr_injective
    (generic_iff_open.mp (degree_spec n))
  obtain ⟨w,f,⟨e⟩,⟨g⟩⟩ := free_on_open (h1.and h2)
  let u := w ∘ Sum.inl
  let v := w ∘ Sum.inr
  let a := (fullEquiv u).symm.trans e
  let b := (fullEquiv v).symm.trans g
  let roots := finProdFinEquiv.symm.trans (Equiv.prodCongr a.symm b.symm)
  let Z i := block (roots i).1.val (roots i).2.val
  have fa : freeData u := by
    intro y
    obtain ⟨D,hD⟩ := f (Sum.elim y 0)
    exact ⟨D,fun t => hD (.inl t)⟩
  have fb : freeData v := by
    intro y
    obtain ⟨D,hD⟩ := f (Sum.elim 0 y)
    exact ⟨D,fun t => hD (.inr t)⟩
  let U := matrixOf u
  let V := matrixOf v
  have crit (i) : critical (block U V) (Z i) :=
    block_critical (roots i).1.property (roots i).2.property
  apply regular_lower (block U V) Z _ crit
  · intro i
    let X := (roots i).1.val
    let Y := (roots i).2.val
    obtain ⟨D,hD⟩ := f (Sum.elim (flat (std m ℂ * X * std m ℂ)) (flat (std n ℂ * Y * std n ℂ)))
    have dx : md D U = std m ℂ * X * std m ℂ := by ext j k; exact hD (.inl (j,k))
    have dy : md D V = std n ℂ * Y * std n ℂ := by ext j k; exact hD (.inr (j,k))
    have cx := (roots i).1.property
    have cy := (roots i).2.property
    exact shift_regular (crit i).1 (block_shift
      (shift_fixed cx (free_bijective fa cx).1 dx) (shift_fixed cy (free_bijective fb cy).1 dy))
  · intro i j eq
    obtain ⟨h,k⟩ := block_inj.mp eq
    exact roots.injective (Prod.ext (Subtype.ext h) (Subtype.ext k))

theorem power_lower (m : ℕ) : 4^m ≤ edDegree m := by
  induction m with
  | zero => exact (degree_bounds 0).1
  | succ m ih =>
    have t := supermultiplicative m 1
    rw [rank_one_degree] at t
    rw [pow_succ]
    exact (Nat.mul_le_mul_right _ ih).trans t

end SP03
end
