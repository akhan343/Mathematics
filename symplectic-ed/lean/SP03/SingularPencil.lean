module
public import SP03.LocalDegree
public import SP03.PartialBlocks

/-! Simplicity of the alternating Gram pencil of a marked residual.
There is no invertibility assumption on this pencil. -/
@[expose] public section
noncomputable section
namespace SP03.Series
open Matrix Filter Topology Pencil
variable {m : ℕ}

def SplitResidual (V : ComplexMat m) :=
  ∃ (R : ComplexMat m) (d : Fin m → ℂ), Function.Injective d ∧ Sp R ∧ gram (V*R) = jd d

theorem split_residual_near {d : Fin m → ℂ} (h : Function.Injective d) :
    ∀ᶠ u in 𝓝 (flat (refMat d)), SplitResidual (matrixOf u) := by
  let w := (flat (refMat d),start d)
  have zero : family w = (w.1,0) := by
    have z : matrixOf (0 : Coords m) = 0 := rfl
    simp [w,family,equations,start,constraint,symPart,z,gram_ref,show flat (0 : ComplexMat m) = 0 from rfl]
  have t : Continuous (fun p : Coords m × Pencil.Aux m => p.2.2.2.2) := by fun_prop
  have inj : ∀ᶠ v in 𝓝 d, Function.Injective v := by
    have q : ∀ᶠ v in 𝓝 d, ∀ i j, i ≠ j → v i ≠ v j := by
      refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
      by_cases e : i = j
      · exact Eventually.of_forall fun _ g => (g e).elim
      have n : ∀ᶠ v in 𝓝 d, v i ≠ v j :=
        (isOpen_ne_fun (continuous_apply i) (continuous_apply j)).mem_nhds (h.ne e)
      exact n.mono fun _ v _ => v
    exact q.mono fun _ g _ _ e => by_contra fun n => g _ _ n e
  have nb : {p : Coords m × Pencil.Aux m | Function.Injective p.2.2.2.2} ∈ 𝓝 w :=
    (t.tendsto w).eventually inj
  have ss := (Pencil.smooth m).hasStrictFDerivAt (x:=w) one_ne_zero
  have hit := image_mem_map (m:=family) nb
  rw [ss.map_nhds_eq_of_surj (Pencil.surjective h ss.hasFDerivAt),zero] at hit
  have a : Continuous (fun u : Coords m => (u,(0:Out m))) := continuous_id.prodMk continuous_const
  filter_upwards [(a.tendsto w.1).eventually_mem hit] with u hu
  obtain ⟨⟨v,x⟩,hx,e⟩ := hu
  obtain ⟨rfl,eq⟩ := Prod.mk.inj (show (v,equations v x) = (u,0) from e)
  refine ⟨matrixOf x.1,x.2.2.2,hx,?_,?_⟩
  · apply sub_eq_zero.mp
    apply remove_slack (B:=matrixOf x.2.1)
    · simp [skew,Matrix.mul_assoc]; abel
    exact congrArg (fun v => matrixOf v.1) eq
  · apply sub_eq_zero.mp
    apply remove_slack (B:=matrixOf x.2.2.1)
    · simp [skew,gram,Matrix.mul_assoc]; abel
    exact congrArg (fun v => matrixOf v.2) eq

def normalMatrix (r c : Idx m) (v : Coords m) : ComplexMat m :=
  of (normalEntry r c v)

theorem normal_cont (r c : Idx m) : Continuous (fun v => flat (normalMatrix r c v)) := by
  apply continuous_pi
  rintro ⟨i,j⟩
  change Continuous (fun v => normalEntry r c v i j)
  have a (k : Idx m) : Continuous (fun v => lowRows r c v k j) := by
    by_cases e : j = c <;> simp only [lowRows,e,ite_true,ite_false] <;> fun_prop
  have b (k : Idx m) : Continuous (fun v => colFactor r c v k) := by
    by_cases e : k = r <;> simp only [colFactor,e,ite_true,ite_false] <;> fun_prop
  by_cases e : i = r <;> simp only [normalEntry,e,ite_true,ite_false] <;> fun_prop

theorem normal_diag (r : Idx m) (d : Idx m → ℂ) (h : d r = 0) :
    ∃ v : Coords m, normalMatrix r r v = diagonal d := by
  let v : Coords m := fun i => if i.1 = i.2 then (if i.1 = r then 1 else d i.1) else 0
  refine ⟨v,Matrix.ext fun i j => ?_⟩
  change normalEntry r r v i j = _
  by_cases hi : i = r
  · subst i
    have l (k) (hk : k ∈ Finset.univ.erase r) : lowRows r r v k j * colFactor r r v k = 0 := by
      simp [colFactor,v,(Finset.mem_erase.mp hk).1]
    rw [normalEntry,ite_eq_left rfl,Finset.sum_eq_zero l,neg_zero]
    simp [diagonal_apply,h]
  · rw [normalEntry,ite_eq_right hi]
    by_cases hj : j = r
    · subst j
      have l (k) (hk : k ∈ Finset.univ.erase r) : v (i,k) * v (r,k) = 0 := by
        simp [v,Ne.symm (Finset.mem_erase.mp hk).1]
      rw [lowRows,ite_eq_left rfl,Finset.sum_eq_zero l,neg_zero,diagonal_apply_ne _ hi]
    · simp [lowRows,v,hj,hi,diagonal_apply]

theorem normal_witness (k : Fin m) :
    ∃ v : Coords m, AlgebraicIndependent ℚ v ∧
      SplitResidual (normalMatrix (.inr k) (.inr k) v) := by
  let d : Fin m → ℂ := fun i => (i.val:ℂ) - (k.val:ℂ)
  have inj : Function.Injective d := by
    intro i j e
    exact Fin.ext (by exact_mod_cast sub_left_inj.mp e)
  let w : Idx m → ℂ := Sum.elim (fun _ => 1) d
  obtain ⟨v,e⟩ := normal_diag (.inr k) w (by simp [w,d])
  have dd : diagonal w = refMat d := by
    ext i j
    rcases i with i|i <;> rcases j with j|j <;>
      simp [w,diagonal_apply,refMat,halves,Matrix.one_apply]
  have t := (normal_cont (.inr k) (.inr k)).tendsto v
  simp only [e,dd] at t
  exact independent_near v (t.eventually (split_residual_near inj))

theorem map_split_residual (f : ℂ ≃+* ℂ) {V : ComplexMat m}
    (h : SplitResidual V) : SplitResidual (f.mapMatrix V) := by
  obtain ⟨R,d,i,s,g⟩ := h
  have j : f.mapMatrix (std m ℂ) = std m ℂ := by
    rw [std_blocks]
    ext i k
    rcases i with i|i <;> rcases k with k|k <;> simp [Matrix.one_apply,apply_ite f]
  have tr (A : ComplexMat m) : f.mapMatrix Aᵀ = (f.mapMatrix A)ᵀ := rfl
  refine ⟨f.mapMatrix R,f ∘ d,f.injective.comp i,?_,?_⟩
  · have t := congrArg f.mapMatrix (show Rᵀ * std m ℂ * R = std m ℂ from s)
    simpa only [Sp,map_mul,tr,j] using t
  · have t := congrArg f.mapMatrix g
    have p : f.mapMatrix (paired d) = paired (f ∘ d) := by
      rw [paired_diag,paired_diag]
      ext i k
      by_cases e : i = k <;> simp [e]
    simpa only [gram,jd,map_mul,tr,j,p] using t

theorem residual_split {U : ComplexMat m} (a : AlgebraicIndependent ℚ (flat U))
    (z : CentreOne U) : SplitResidual (U-z.val) := by
  have nz : z.val ≠ 0 := fun e => by simpa [e] using z.property.2
  have ex : Nonempty (Fin m) := by
    by_contra e
    apply nz
    ext i j
    rcases i with i|i <;> exact (e ⟨i⟩).elim
  obtain ⟨k⟩ := ex
  let r : Idx m := .inr k
  obtain ⟨v,b,h⟩ := normal_witness k
  have p := every_pivot a z r r
  obtain ⟨f,e⟩ := conjugate b (encode_independent a z p)
  have l : f.mapMatrix (normalMatrix r r v) = U-z.val := by
    ext i j
    change f (normalEntry r r v i j) = _
    rw [decode_normal z.property.1 z.property.2 p]
    simp only [normalEntry,lowRows,colFactor,map_mul,map_neg,map_sum,apply_ite f,map_one,e]
  rw [← l]
  exact map_split_residual f h

end SP03.Series
end
