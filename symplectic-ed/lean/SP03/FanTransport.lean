module
public import SP03.FanBranch

/-! An independent first block can be chosen while keeping every tail solution fixed. -/
@[expose] public section
noncomputable section
namespace SP03.Fan
open Matrix PrimeLift PrimeFiber Matching

open Filter Topology
variable {m n l r : ℕ}

theorem relative_near {a : Data r} {b : Idx n → ℂ} (v : AlgebraicIndependent ℚ b)
    {P : Data r → Prop} (h : ∀ᶠ x in 𝓝 a, P x) :
    ∃ x : Data r, AlgebraicIndependent ℚ (Sum.elim x b) ∧ P x := by
  obtain ⟨w,i,_⟩ := independent_on_open (P:=fun _ : Idx (r+1) ⊕ Idx n → ℂ => True)
    ⟨1,one_ne_zero,fun _ _ => trivial⟩
  obtain ⟨f,e⟩ := Series.conjugate (i.comp _ Sum.inr_injective) v
  let y := f ∘ w ∘ Sum.inl
  have u : AlgebraicIndependent ℚ (Sum.elim y b) := by
    have e' : Sum.elim y b = f ∘ w := by
      funext j
      cases j with
      | inl => rfl
      | inr i => exact (e i).symm
    rw [e']
    let F : ℂ →ₐ[ℚ] ℂ := ⟨f.toRingHom,fun r => map_ratCast f r⟩
    exact i.map' (f:=F) f.injective
  let L (t : ℂ) (i : Idx (r+1)) := y i+t*(a i-y i)
  have p (i) : PolyFn fun t => Sum.elim (L t) b i := by
    cases i with
    | inl i => exact (PolyFn.const _).add (PolyFn.var.mul (.const _))
    | inr i => exact PolyFn.const _
  have z : L 0=y := by funext i; simp [L]
  have o : L 1=a := by funext i; simp [L]
  have c : Continuous L := by unfold L; fun_prop
  have r : ∀ᶠ t in 𝓝 (1:ℂ), P (L t) := (c.tendsto 1).eventually (o.symm ▸ h)
  obtain ⟨t,k,q⟩ := ((dependent_countable p (by rwa [z])).dense_compl ℂ).inter_nhds_nonempty r
  exact ⟨L t,not_not.mp k,q⟩

theorem glued_continuous {Y : ComplexMat n} : Continuous (fun A : ComplexMat m => block A Y) := by
  apply continuous_matrix
  intro i j
  obtain ⟨i,rfl⟩ := (mergeIdx m n).surjective i
  obtain ⟨j,rfl⟩ := (mergeIdx m n).surjective j
  simp only [block_apply]
  rcases i with i|i <;> rcases j with j|j
  · exact (continuous_apply j).comp (continuous_apply i)
  all_goals exact continuous_const

theorem promote (T : Line r) (s : Supply n l) :
    ∃ (a : Data r) (b : Idx n → ℂ) (X : ComplexMat (r+1)) (Y : Fin l → ComplexMat n),
      AlgebraicIndependent ℚ (Sum.elim a b) ∧ Plain X ∧ Function.Injective Y ∧
      ∀ i, Joint a b X (Y i) := by
  obtain ⟨a,b,Y,g,u,y,k⟩ := start T s
  obtain ⟨X,x,v,h⟩ := local_head T g
  have r : ∀ᶠ d in 𝓝 a, ∀ i, Function.Injective
      (linOp (block (diagonal d) (diagonal b)) (block (X d) (Y i))) := by
    apply eventually_all.mpr
    intro i
    exact near_regular (t:=a) (U:=fun d => block (diagonal d) (diagonal b))
      (X:=fun d => block (X d) (Y i)) (glued_continuous.comp (cv_diag (r+1))).continuousAt
      (glued_continuous.continuousAt.comp v) (by rw [x]; exact (k i).2.2)
  obtain ⟨d,j,⟨c,p⟩,q⟩ := relative_near u (h.and r)
  exact ⟨d,b,X d,Y,j,p,y,fun i => ⟨block_critical c (k i).1.1,q i⟩⟩

end SP03.Fan
