module
public import SP03.ConeNearest

/-! Every admissible rank occurs at generic complex data. A Euclidean
neighborhood inside the real data space meets each complex principal open. -/
@[expose] public section
noncomputable section
namespace SP03.Series
open Matrix Filter Topology Metric
variable {m r : ℕ}

def north (h : r ≤ m) : Fin r ↪ Idx m :=
  ⟨fun i => .inl (Fin.castLE h i),fun _ _ e => Fin.ext (congrArg (Fin.val (n:=m)) (Sum.inl.inj e))⟩

open Classical in
def reference (h : r ≤ m) (K : Type) [Field K] : Mat m K :=
  Matrix.diagonal fun i => if i ∈ Set.range (north h) then 1 else 0

theorem reference_rank (h : r ≤ m) (K : Type) [Field K] :
    (reference h K).rank=r := by
  classical
  unfold reference
  rw [rank_diagonal]
  have f (i : Idx m) : ((if i ∈ Set.range (north h) then 1 else 0 : K) ≠ 0) =
      (i ∈ Set.range (north h)) := by split <;> simp_all
  simp_rw [f]
  exact (Fintype.card_congr (Equiv.ofInjective _ (north h).injective).symm).trans
    (Fintype.card_fin r)

theorem reference_iso (h : r ≤ m) (K : Type) [Field K] :
    (reference h K)ᵀ * std m K * reference h K=0 := by
  classical
  unfold reference
  rw [diagonal_transpose]
  ext i j
  rcases i with i|i <;> rcases j with j|j <;>
    simp [Matrix.mul_diagonal,Matrix.diagonal_mul,std_blocks,Set.mem_range,north]

theorem ref_cone (h : r ≤ m) : reference h ℝ ∈ realCone m r := by
  have t : (reference h ℝ)ᵀ = reference h ℝ := diagonal_transpose _
  exact ⟨reference_iso h ℝ,by simpa only [t] using reference_iso h ℝ,(reference_rank h ℝ).le⟩

def realOf (x : Entry m → ℝ) : Mat m ℝ := Matrix.of fun i j => x (i,j)

theorem real_open {Z : Mat m ℝ} {p : Mat m ℝ → Prop} {q : Coords m → Prop}
    (v : ∀ᶠ U in 𝓝 Z, p U) (o : OnOpen q) :
    ∃ U, p U ∧ q (flat (Complex.ofRealHom.mapMatrix U)) := by
  obtain ⟨f,n,k⟩ := o
  let s := fun i : Entry m => Z i.1 i.2
  have h : Continuous (realOf (m:=m)) := continuous_matrix fun i j => continuous_apply (i,j)
  have u : ∀ᶠ x in 𝓝 s, p (realOf x) := (h.continuousAt (x:=s)).eventually (p:=p) v
  obtain ⟨ε,pos,g⟩ := Metric.eventually_nhds_iff.mp u
  let D (i : Entry m) := Complex.ofReal '' ball (s i) ε
  have d (i) : (D i).Infinite :=
    (infinite_of_mem_nhds (s i) (ball_mem_nhds _ pos)).image Complex.ofReal_injective.injOn
  by_contra bad
  apply n
  apply MvPolynomial.funext_set D d
  intro x hx
  have w (i) : ∃ y ∈ ball (s i) ε, (y:ℂ)=x i := hx i trivial
  choose y l e using w
  have xy : flat (Complex.ofRealHom.mapMatrix (realOf y))=x := funext e
  rw [map_zero]
  by_contra nz
  apply bad
  exact ⟨realOf y,g ((dist_pi_lt_iff pos).mpr fun i => l i),xy.symm ▸ k x nz⟩

theorem realWitness (h : r ≤ m) :
    ∃ U X : Mat m ℝ, (sideField U X ∧ sideField Uᵀ Xᵀ ∧ X.rank=r) ∧
    Nonempty (Centre (Complex.ofRealHom.mapMatrix U) r ≃ Fin (centreCount m r)) := by
  have v := centre_near (ref_cone h) (reference_rank h ℝ)
  obtain ⟨U,⟨X,b⟩,e⟩ := real_open v (centre_generic m r)
  rw [matrix_flat] at e
  exact ⟨U,X,b,e⟩

theorem real_flip (X : Mat m ℝ) : Complex.ofRealHom.mapMatrix Xᵀ=(Complex.ofRealHom.mapMatrix X)ᵀ :=
  Matrix.ext fun _ _ => rfl

theorem embed_real {U X : Mat m ℝ} (c : sideField U X) (d : sideField Uᵀ Xᵀ) (e : X.rank=r) :
    Nonempty (Centre (Complex.ofRealHom.mapMatrix U) r) := by
  have u := (side_change Complex.ofRealHom U X).mpr c
  have v := (side_change Complex.ofRealHom Uᵀ Xᵀ).mpr d
  rw [real_flip,real_flip] at v
  have k : (Complex.ofRealHom.mapMatrix X).rank=r := by
    rw [RingHom.mapMatrix_apply,rank_map,e]
  exact ⟨⟨_,⟨u,v⟩,k⟩⟩

theorem centre_positive (h : r ≤ m) : 0 < centreCount m r := by
  obtain ⟨U,X,⟨c,d,e⟩,⟨b⟩⟩ := realWitness h
  obtain ⟨x⟩ := embed_real c d e
  exact Nat.zero_lt_of_lt (b x).isLt

theorem centre_nonempty {U : ComplexMat m} (a : AlgebraicIndependent ℚ (flat U)) (h : r ≤ m) :
    Nonempty (Centre U r) := by
  obtain ⟨e⟩ := centre_spec a r
  exact ⟨e.symm ⟨0,centre_positive h⟩⟩

end SP03.Series
end
