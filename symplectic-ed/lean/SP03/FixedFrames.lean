module
public import SP03.SymplecticFrames

/-! Choosing both symplectic frames over the field fixed by all
normal variations of the data. -/
@[expose] public section
noncomputable section
namespace SP03.Series
open Matrix
variable {m n : ℕ} {L : Type} [Field L] {H K : Mat m L} {U Z : ComplexMat m}

theorem map_dag (f : L →+* ℂ) (E : Rect m n L) :
    (dag E).map f = dag (E.map f) := by
  have j (m : ℕ) : (std m L).map f = std m ℂ := by
    rw [std_blocks,std_blocks]
    ext i k
    rcases i with i|i <;> rcases k with k|k <;>
      simp [Matrix.one_apply,apply_ite f]
  have t : (Eᵀ).map f = (E.map f)ᵀ := rfl
  have neg (A : Rect n m L) : (-A).map f = -(A.map f) := by ext; simp
  rw [dag,dag,neg,Matrix.map_mul,Matrix.map_mul,j,j,t]

theorem lift_sharp (f : L →+* ℂ) (A : Mat m L) :
    f.mapMatrix (sharp A) = sharp (f.mapMatrix A) := map_dag f A

theorem lift_complement (f : L →+* ℂ) (H K : Mat m L) :
    f.mapMatrix (complement H K)=complement (f.mapMatrix H) (f.mapMatrix K) := by
  rw [complement,complement,map_sub,map_one,map_add,map_mul,map_mul,lift_sharp,lift_sharp]

theorem DualPair.change (j : DualPair H K) (f : L →+* ℂ) :
    DualPair (f.mapMatrix H) (f.mapMatrix K) := by
  constructor
  · simpa only [lift_sharp,map_mul,map_zero] using congrArg f.mapMatrix j.iso
  · simpa only [lift_sharp,map_mul,map_zero] using congrArg f.mapMatrix j.rev
  · simpa only [lift_sharp,map_mul,map_zero] using congrArg f.mapMatrix j.alt
  · simpa only [lift_sharp,map_mul,map_zero] using congrArg f.mapMatrix j.back
  · simpa only [lift_sharp,map_mul] using congrArg f.mapMatrix j.right
  · simpa only [lift_sharp,map_mul] using congrArg f.mapMatrix j.left

theorem lift_inj (m : ℕ) (f : L →+* ℂ) : Function.Injective (f.mapMatrix : Mat m L → ComplexMat m) := by
  intro A B e
  exact Matrix.ext fun i j => f.injective (congrArg (fun M : ComplexMat m => M i j) e)

theorem lift_basis [CharZero L] (j : DualPair H K) (f : L →+* ℂ)
    (l : (f.mapMatrix H).rank+n=m) :
    ∃ E : Rect m n L, Embeds (complement (f.mapMatrix H) (f.mapMatrix K)) (E.map f) := by
  have a := (j.change f).cut
  have b := dim_complement (j.change f)
  rw [← lift_complement] at a b
  let P := complement H K
  have s : sharp P=P := lift_inj m f (by rw [lift_sharp]; exact a.self)
  have t : P*P=P := lift_inj m f (by rw [map_mul]; exact a.sq)
  have d : P.rank = 2*n := by
    rw [← P.rank_map f]
    exact b.trans (by omega)
  obtain ⟨E,h⟩ := symplectic_basis s t d
  refine ⟨E,?_,?_⟩
  · rw [← map_dag,← Matrix.map_mul,h.small]
    exact map_one f.mapMatrix
  · rw [← map_dag,← Matrix.map_mul,h.large]
    exact lift_complement _ _ _

theorem fixed_frames (a : AlgebraicIndependent ℚ (flat U)) (c : central U Z) :
    ∃ (K : ComplexMat m) (E F : Rect m (m-Z.rank) (fixed U Z)),
    DualPair (flipJ Z) K ∧
    Embeds (complement (flipJ Z) K) (E.map (fixed U Z).subtype) ∧
    Embeds (complement (sharp (flipJ Z)) (sharp K)) (F.map (fixed U Z).subtype) := by
  let f := (fixed U Z).subtype
  let A : Mat m (fixed U Z) := of fun i j => ⟨flipJ Z i j,fixed_central a c i j⟩
  have e : f.mapMatrix A = flipJ Z := rfl
  obtain ⟨s,t⟩ := central_isotropic c
  have sa : sharp A*A=0 := lift_inj m f (by rw [map_mul,lift_sharp,e,s,map_zero])
  have ta : A*sharp A=0 := lift_inj m f (by rw [map_mul,lift_sharp,e,t,map_zero])
  obtain ⟨B,j⟩ := dual_pair sa ta
  have l : (f.mapMatrix A).rank + (m-Z.rank)=m := by
    rw [e,← rank_sharp,sharp_flip,Matrix.rank_neg,rank_transpose,Nat.add_sub_of_le (rank_bound c)]
  obtain ⟨E,h⟩ := lift_basis j f l
  obtain ⟨G,g⟩ := lift_basis j.adj f (n:=m-Z.rank) (by rw [lift_sharp,rank_sharp,l])
  rw [lift_sharp,lift_sharp,e] at g
  exact ⟨_,E,G,j.change f,h,g⟩
end SP03.Series
end
