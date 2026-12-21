module
public import SP03.CentralBlocks

/-! Simultaneous specialization for all direct sums, with one polynomial
of degree at most the generic count at the target rank. -/
@[expose] public section
noncomputable section
namespace SP03.Series
open Matrix Polynomial
variable {m n r i j : ℕ}

theorem reference_bar (h : i ≤ m) : bar (reference h ℂ) = reference h ℂ := by
  classical
  ext a b
  simp only [bar,reference,diagonal_apply,RingHom.mapMatrix_apply,Matrix.map_apply]
  split_ifs <;> simp

theorem reference_incident (h : i ≤ m) : incident (reference h ℂ) 0 := by
  have e : (reference h ℂ)ᵀ = reference h ℂ := diagonal_transpose _
  have l : normalEq (reference h ℂ) 0 := ⟨reference_iso _ _,by simp [skew]⟩
  exact ⟨l,by rwa [e,transpose_zero]⟩

theorem from_reference {U Y : ComplexMat m} (h : i ≤ m) (c : central U Y) (y : Y.rank=i) :
    ∃ G H Z W : ℂ → ComplexMat m, orbitPath G ∧ orbitPath H ∧
      (∀ s, Z s = carry (G s) (H s) (reference h ℂ)) ∧
      PolyMat W ∧ W 0 = 0 ∧ (∀ s, incident (Z s) (W s)) ∧ Z 1 = Y ∧ Z 1 + W 1 = U := by
  let X := reference h ℂ
  have x : central X X := incident_iff.mpr (by rw [sub_self]; exact reference_incident h)
  obtain ⟨A,B,a,b,e⟩ := centre_orbit x c ((reference_rank h ℂ).trans y.symm)
  obtain ⟨G,p,g₀,g₁,g⟩ := sp_path (identity_sp _) a
  obtain ⟨H,q,h₀,h₁,l⟩ := sp_path (identity_sp _) b
  let M := covary (sharp A) (sharp B) (U-Y)
  have u : incident X M := by
    have f := (incident_iff.mp c).move (sharp_symplectic a) (sharp_symplectic b)
    rw [← show carry A B X=Y from e,uncarry a b] at f
    unfold M
    rw [← show carry A B X=Y from e]
    exact f
  let Z := fun s => carry (G s) (H s) X
  have z : Z 1=Y := by rw [show Z 1=carry (G 1) (H 1) X from rfl,g₁,h₁]; exact e
  refine ⟨G,H,Z,fun s => s • covary (G s) (H s) M,⟨p,g₀,g⟩,⟨q,h₀,l⟩,fun _ => rfl,
    PolyMat.smul .var (covary_poly p q M),zero_smul _ _,?_,z,?_⟩
  · intro s
    have t := u.move (g s) (l s)
    simpa using t.combo t s 0
  · simp only [z,g₁,h₁,one_smul,M,anticovary a b]
    abel

theorem combined_table (m n : ℕ) (hr : r ≤ m+n) :
    ∃ b : Table (m+n) (centreCount (m+n) r), (∃ i, b i ≠ 0) ∧
      ∀ (U X : ComplexMat m) (V Y : ComplexMat n), central U X → central V Y →
        X.rank ≤ m → Y.rank ≤ n → X.rank + Y.rank = r → ∀ D : ComplexMat (m+n),
        readTable b (overlay (inBlock m n) (block U V) D)
          (value (block U V) (block X Y)) = 0 := by
  obtain ⟨b,v,e⟩ := initial_table (inBlock m n) hr
  refine ⟨b,v,fun U X V Y c d i j rxy D => ?_⟩
  obtain ⟨G,H,Z,W,g,h,z,w,o,a,u,l⟩ := from_reference i c rfl
  obtain ⟨G',H',Z',W',g',h',z',w',o',a',u',l'⟩ := from_reference j d rfl
  let R := block (reference i ℂ) (reference j ℂ)
  have x : incident R 0 := by
    simpa only [block_zero] using block_incident (reference_incident i) (reference_incident j)
  have re : bar R=R := by rw [show R=block _ _ from rfl,block_bar,reference_bar,reference_bar]
  have rank : R.rank=r := by unfold R; rw [block_rank,reference_rank,reference_rank,rxy]
  have t (s) : block (Z s) (Z' s) = carry (block (G s) (G' s)) (block (H s) (H' s)) R := by
    simp only [R,z,z',carry,block_tr,block_mul]
  have y := orbit_initial e x re rank (block_path g g') (block_path h h') t
    (block_poly w w') (by simp only [o,o',block_zero])
    (fun s => block_incident (a s) (a' s))
    (fun s => by rw [block_add]; exact block_supported _ _) D
  rwa [block_add,l,l',u,u'] at y

def blockValue (U : ComplexMat m) (V : ComplexMat n) (X : ComplexMat m) (Y : ComplexMat n) :=
  value (block U V) (block X Y)

theorem combined_roots (m n : ℕ) (hr : r ≤ m+n) {D : ComplexMat (m+n)}
    (a : AlgebraicIndependent ℚ (flat D)) :
    ∃ p : Polynomial ℂ, p ≠ 0 ∧ p.natDegree ≤ centreCount (m+n) r ∧
      ∀ X Y, central (projL m n D) X → central (projR m n D) Y →
        X.rank ≤ m → Y.rank ≤ n → X.rank + Y.rank = r →
        p.IsRoot (blockValue (projL m n D) (projR m n D) X Y) := by
  obtain ⟨b,⟨i,ne⟩,t⟩ := combined_table m n hr
  let A : CurveEquation (centreCount (m+n) r) := fun l => C (MvPolynomial.aeval (flat D) (b l))
  have z : (A i).eval 0 ≠ 0 := by
    rw [show A i=C _ from rfl,eval_C]
    exact fun e => ne (algebraicIndependent_iff.mp a _ e)
  refine ⟨initialEquation A,initial_nonzero ⟨i,z⟩,initial_bound A,fun X Y x y h k e => ?_⟩
  have w := t _ _ _ _ x y h k e D
  rw [overlay_proj] at w
  rw [Polynomial.IsRoot]
  simp only [initialEquation,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,A]
  exact w

end SP03.Series
end
