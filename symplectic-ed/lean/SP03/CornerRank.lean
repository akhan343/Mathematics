module
public import SP03.CentreParity

/-! The leading corner of every size up to the rank is nonsingular
at every central point over independent data. No basis choice is needed. -/
@[expose] public section
noncomputable section
namespace SP03.Series
open Matrix
variable {m r k : ℕ} {U V Y Z : ComplexMat m}

def corner (h : k ≤ m) {R : Type} [CommRing R] (A : Mat m R) :=
  (A.submatrix (north h) (north h)).det

theorem map_corner (h : k ≤ m) {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) (A : Mat m R) : f (corner h A)=corner h (f.mapMatrix A) := by
  unfold corner
  rw [RingHom.map_det]
  rfl

theorem corner_path (h : k ≤ m) {Q : ℂ → ComplexMat m} (b : PolyMat Q) :
    PolyFn (fun t => corner h (Q t)) := by
  choose M u using b
  let N : Mat m (Polynomial ℂ) := of M
  refine ⟨corner h N,fun t => ?_⟩
  have w : (Polynomial.evalRingHom t).mapMatrix N=Q t := Matrix.ext fun i j => u i j t
  exact (map_corner h (Polynomial.evalRingHom t) N).trans (congrArg (corner h) w)

theorem reference_corner (h : r ≤ m) (e : k ≤ r) : corner (e.trans h) (reference h ℂ)=1 := by
  classical
  have b (i : Fin k) : north (e.trans h) i ∈ Set.range (north h) := ⟨Fin.castLE e i,rfl⟩
  have w : (reference h ℂ).submatrix (north (e.trans h)) (north (e.trans h))=1 := by
    ext i j
    simp only [submatrix_apply,reference,diagonal_apply,Matrix.one_apply,
      (north (e.trans h)).injective.eq_iff,b,ite_true]
  rw [corner,w,det_one]

theorem reference_central (h : r ≤ m) : central (reference h ℂ) (reference h ℂ) := by
  have w : (reference h ℂ)ᵀ=reference h ℂ := diagonal_transpose _
  have z : side (reference h ℂ) (reference h ℂ) :=
    ⟨reference_iso h ℂ,fun _ _ => by simp [pairing]⟩
  exact ⟨z,by rw [w]; exact z⟩

theorem corner_spread (a : AlgebraicIndependent ℚ (flat U)) (c : central U Z)
    (h : k ≤ m) (w : corner h Z=0) (b : central V Y) (e : Z.rank=Y.rank) :
    corner h Y=0 := by
  obtain ⟨φ,g⟩ := embed_data a
  let W : Mat m (Probe m) := of fun i j => MvPolynomial.X (i,j)
  have t (ψ : DataField m →+* ℂ) (A : ComplexMat m) :
      readAt ψ A (corner h W)=corner h A := by
    rw [map_corner,show (readAt ψ A).mapMatrix W=A from Matrix.ext fun i j => read_var ψ A (i,j)]
  obtain ⟨P,Q,u,z,g₀,_,_,z₁,l⟩ := centre_path c b e
  by_contra ne
  have pol := corner_path h z
  have n : corner h (Q 1) ≠ 0 := by rwa [z₁]
  have ip : ∀ i, PolyFn fun x => flat (P x) i := fun i => u i.1 i.2
  obtain ⟨x,ax,nx⟩ := (independent_infinite ip (by rwa [g₀])).exists_notMem_finite
    (pol.finite_zero n)
  obtain ⟨ψ,d⟩ := embed_data ax
  apply nx
  exact (t ψ (Q x)).symm.trans (probe_vanishes a g c ((t φ Z).trans w) (l x).1
    (l x).2.symm ψ d)

theorem corner_rank (a : AlgebraicIndependent ℚ (flat U)) (c : central U Z)
    (h : k ≤ m) : corner h Z ≠ 0 ↔ k ≤ Z.rank := by
  constructor
  · intro e
    have l := rank_submatrix_le Z (north h) (north h)
    rwa [rank_of_det_ne_zero e,Fintype.card_fin] at l
  · intro t w
    have e := corner_spread a c h w (reference_central (rank_bound c))
      (reference_rank (rank_bound c) ℂ).symm
    exact one_ne_zero ((reference_corner (rank_bound c) t).symm.trans e)

theorem corner_rank_eq (a : AlgebraicIndependent ℚ (flat U)) (c : central U Z)
    (h : r ≤ m) : Z.rank=r ↔ corner h Z ≠ 0 ∧ ∀ k : r+1 ≤ m, corner k Z=0 := by
  rw [corner_rank a c]
  constructor
  · rintro e
    exact ⟨e.ge,fun k => by_contra fun n => (Nat.not_succ_le_self r)
      (((corner_rank a c k).mp n).trans e.le)⟩
  · rintro ⟨l,t⟩
    apply le_antisymm _ l
    exact Nat.le_of_not_gt fun v => (corner_rank a c (v.trans_le (rank_bound c))).mpr v (t _)

end SP03.Series
end
