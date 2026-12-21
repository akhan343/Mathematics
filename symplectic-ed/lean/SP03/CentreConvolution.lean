module
public import SP03.BlockSpecialization

/-! The central counts satisfy a coefficientwise convolution inequality.
Distinct block pairs of any ranks are separated by derivations. -/
@[expose] public section
noncomputable section
namespace SP03.Series
open Matrix Polynomial
open scoped ComplexOrder
variable {m n r : ℕ} {D : ComplexMat (m+n)}

theorem independent_projections (m n : ℕ) {D : ComplexMat (m+n)}
    (a : AlgebraicIndependent ℚ (flat D)) :
    AlgebraicIndependent ℚ (flat (projL m n D)) ∧ AlgebraicIndependent ℚ (flat (projR m n D)) := by
  let l := fun i : Idx m => mergeIdx m n (.inl i)
  let h := fun i : Idx n => mergeIdx m n (.inr i)
  have p : Function.Injective l := (mergeIdx m n).injective.comp Sum.inl_injective
  have q : Function.Injective h := (mergeIdx m n).injective.comp Sum.inr_injective
  exact ⟨a.comp (Prod.map l l) (p.prodMap p),a.comp (Prod.map h h) (q.prodMap q)⟩

theorem derivative_block (a : AlgebraicIndependent ℚ (flat D)) (A : ComplexMat m)
    (B : ComplexMat n) :
    ∃ d : Derivation ℚ ℂ ℂ, md d (block (projL m n D) (projR m n D)) = block A B := by
  obtain ⟨d,h⟩ := independent_free a (flat (block A B))
  refine ⟨d,?_⟩
  rw [block_md,block_inj]
  constructor
  · ext i j
    exact (h (mergeIdx m n (.inl i),mergeIdx m n (.inl j))).trans
      (block_apply A B (.inl i) (.inl j))
  · ext i j
    exact (h (mergeIdx m n (.inr i),mergeIdx m n (.inr j))).trans
      (block_apply A B (.inr i) (.inr j))

theorem block_separation (a : AlgebraicIndependent ℚ (flat D))
    {X X' : ComplexMat m} {Y Y' : ComplexMat n}
    (x : central (projL m n D) X) (y : central (projR m n D) Y)
    (u : central (projL m n D) X') (v : central (projR m n D) Y')
    (e : blockValue (projL m n D) (projR m n D) X Y =
         blockValue (projL m n D) (projR m n D) X' Y') : X=X' ∧ Y=Y' := by
  let M := block X Y - block X' Y'
  obtain ⟨d,h⟩ := derivative_block a (bar (X-X')) (bar (Y-Y'))
  have k : block (bar (X-X')) (bar (Y-Y')) = bar M := by rw [← block_bar,← block_sub]
  have t := congrArg d e
  rw [blockValue,blockValue,central_envelope (block_central x y),
    central_envelope (block_central u v),h,k,mul_right_inj' (by norm_num : (2:ℂ) ≠ 0),
    pairing_swap,pairing_swap _ (bar M),pairing,pairing,Matrix.mul_sub,Matrix.mul_sub,
    trace_sub,trace_sub,sub_right_inj] at t
  have z : pairing (bar M) M=0 := by
    change pairing (bar M) (block X Y - block X' Y')=0
    rw [pairing,Matrix.mul_sub,trace_sub,t,sub_self]
  have s : M=0 := trace_conjTranspose_mul_self_eq_zero_iff.mp z
  exact block_inj.mp (sub_eq_zero.mp s)

abbrev PairIndex (m n r : ℕ) :=
  Σ i : Fin (m+1), Σ j : Fin (n+1), Fin (if i.val+j.val=r then 1 else 0) ×
    Fin (centreCount m i.val) × Fin (centreCount n j.val)

def convolution (A : Fin (m+1) → ℕ) (B : Fin (n+1) → ℕ) (r : ℕ) :=
  ∑ i, ∑ j, if i.val + j.val = r then A i * B j else 0

def counts (m : ℕ) := fun i : Fin (m+1) => centreCount m i.val

theorem pairIndex_card (m n r : ℕ) :
    Fintype.card (PairIndex m n r) = convolution (counts m) (counts n) r := by
  simp only [PairIndex,convolution,counts,Fintype.card_sigma,Fintype.card_prod,Fintype.card_fin]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by split <;> simp

theorem centre_convolution (m n r : ℕ) :
    convolution (counts m) (counts n) r ≤ centreCount (m+n) r := by
  classical
  by_cases hr : r ≤ m+n
  case neg =>
    have w (i : Fin (m+1)) (j : Fin (n+1)) : i.val+j.val ≠ r := by omega
    simp [convolution,w]
  obtain ⟨D,a,_⟩ := witnesses (m+n)
  obtain ⟨u,v⟩ := independent_projections m n a
  obtain ⟨p,ne,b,g⟩ := combined_roots m n hr a
  let l := fun i : Fin (m+1) => (centre_spec u i.val).some.symm
  let h := fun j : Fin (n+1) => (centre_spec v j.val).some.symm
  let f : PairIndex m n r → ℂ := fun w =>
    blockValue (projL m n D) (projR m n D) (l w.1 w.2.2.2.1).val (h w.2.1 w.2.2.2.2).val
  have inj : Function.Injective f := by
    rintro ⟨i,j,k,x,y⟩ ⟨i',j',k',x',y'⟩ e
    obtain ⟨s,t⟩ := block_separation a (l i x).property.1 (h j y).property.1
      (l i' x').property.1 (h j' y').property.1 e
    have eq : i=i' := Fin.ext ((l i x).property.2.symm.trans
      ((congrArg Matrix.rank s).trans (l i' x').property.2))
    have eq' : j=j' := Fin.ext ((h j y).property.2.symm.trans
      ((congrArg Matrix.rank t).trans (h j' y').property.2))
    subst i' j'
    have a₁ := (l i).injective (Subtype.ext s)
    have a₂ := (h j).injective (Subtype.ext t)
    have a₃ : k=k' := by
      have s : (if i.val+j.val=r then 1 else 0 : ℕ) ≤ 1 := by split <;> decide
      omega
    rw [a₁,a₂,a₃]
  have e : Finset.univ.image f ⊆ p.roots.toFinset := by
    intro w hw
    obtain ⟨⟨i,j,k,x,y⟩,_,rfl⟩ := Finset.mem_image.mp hw
    have e : i.val+j.val=r := by
      have kk := k.isLt
      split at kk <;> omega
    refine Multiset.mem_toFinset.mpr ((mem_roots ne).mpr (g _ _ (l i x).property.1
      (h j y).property.1 ?_ ?_ ?_))
    · rw [(l i x).property.2]; omega
    · rw [(h j y).property.2]; omega
    · rw [(l i x).property.2,(h j y).property.2,e]
  have s := ((Finset.card_le_card e).trans (Multiset.toFinset_card_le _)).trans
    ((card_roots' _).trans b)
  rwa [Finset.card_image_of_injective _ inj, Finset.card_univ, pairIndex_card] at s

end SP03.Series
end
