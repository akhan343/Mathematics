module
public import SP03.SymRankMarked
public import SP03.OddTransfer

/-! Cancelling one homogenizer can be encoded as a linear side condition.
The only rank in the unfavorable direction is the rank of the matrix
of top terms before cancellation. A separate copy of the same constraint
is used for each multiplier, together with unrestricted ordinary rows. -/
@[expose] public section
noncomputable section
namespace SP03.SymRank.Stack
open Matrix Module SP03.Odd.Syzygy SP03.SymmetricCut
set_option maxHeartbeats 2000000

variable {R K L : Type} [CommRing R] [Field K] [Field L]
  {D E J H W : Type} [Fintype D] [Fintype E] [Fintype J] [Fintype H] [Fintype W]
  [DecidableEq D]

def repeatTop (D E : Type) [DecidableEq D] (A : Matrix H J R) :
    Matrix (D × H) (E ⊕ D × J) R := of fun i j =>
  match j with
  | .inl _ => 0
  | .inr (d,k) => if i.1 = d then A i.2 k else 0

omit [Fintype H] in
theorem component (A : Matrix H J K) (v : E ⊕ D × J → K) (d : D) (i : H) :
    (repeatTop D E A *ᵥ v) (d,i) = (A *ᵥ (fun j => v (.inr (d,j)))) i := by
  simp [mulVec,dotProduct,Fintype.sum_sum_type,Fintype.sum_prod_type,repeatTop,ite_mul]

omit [Fintype H] in
def kernel (A : Matrix H J K) :
    (repeatTop D E A).mulVecLin.ker ≃ₗ[K] (E → K) × (D → A.mulVecLin.ker) where
  toFun v := (fun i => v.val (.inl i), fun d =>
    ⟨fun j => v.val (.inr (d,j)),by
      rw [LinearMap.mem_ker,mulVecLin_apply]
      ext i
      rw [← component]
      exact congrFun (LinearMap.mem_ker.mp v.property) (d,i)⟩)
  invFun w := ⟨Sum.elim w.1 (fun l => (w.2 l.1).val l.2),by
    rw [LinearMap.mem_ker,mulVecLin_apply]
    ext ⟨d,i⟩
    rw [component]
    exact congrFun (LinearMap.mem_ker.mp (w.2 d).property) i⟩
  left_inv v := by ext (i|⟨d,j⟩) <;> rfl
  right_inv v := by rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype H] in
theorem rank_repeat (D E : Type) [Fintype D] [Fintype E] [DecidableEq D] (A : Matrix H J K) :
    (repeatTop D E A).rank = Fintype.card D * A.rank := by
  have z := (repeatTop D E A).mulVecLin.finrank_range_add_finrank_ker
  have e := A.mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_range_mulVecLin,finrank_pi] at e
  rw [finrank_range_mulVecLin,(kernel (D:=D) (E:=E) A).finrank_eq,
      finrank_prod,finrank_pi,finrank_pi_fintype,finrank_pi,
      Fintype.card_sum,Fintype.card_prod,Finset.sum_const,Finset.card_univ,smul_eq_mul] at z
  rw [← e,mul_add] at z
  omega

/-- The column image restricted by the repeated top-degree condition. -/
def validImage (A : Matrix H J K) (C : Matrix W (E ⊕ D × J) K) :=
  (repeatTop D E A).mulVecLin.ker.map C.mulVecLin

theorem stack_rank (f : R →+* K) (hf : Function.Injective f) (g : R →+* L)
    (A : Matrix H J R) (C : Matrix W (E ⊕ D × J) R)
    (top : (A.map f).rank ≤ (A.map g).rank) :
    finrank L (validImage (A.map g) (C.map g)) ≤
      finrank K (validImage (A.map f) (C.map f)) := by
  have v := special_le f hf g (fromRows (repeatTop D E A) C)
  have eq {B : Type} [Field B] (h : R →+* B) :
      (fromRows (repeatTop D E A) C).map h =
        fromRows (repeatTop D E (A.map h)) (C.map h) := by
    ext (⟨d,i⟩|i) (l|⟨e,j⟩) <;> simp [repeatTop,apply_ite (⇑h)]
  rw [eq,eq,stacked,stacked,rank_repeat,rank_repeat] at v
  unfold validImage
  have h := Nat.mul_le_mul_left (Fintype.card D) top
  omega

theorem transfer (f : R →+* K) (hf : Function.Injective f) (g : R →+* L)
    (A : Matrix H J R) (C : Matrix W (E ⊕ D × J) R)
    (top : (A.map f).rank ≤ (A.map g).rank)
    (cover : validImage (A.map g) (C.map g) = ⊤) :
    validImage (A.map f) (C.map f) = ⊤ := by
  have l := stack_rank f hf g A C top
  rw [cover,finrank_top,finrank_pi] at l
  exact Submodule.eq_top_of_finrank_eq
    ((Submodule.finrank_le _).antisymm (by rw [finrank_pi]; exact l))

/-- Apply the stacked matrix to the degree-nine projected words. Free columns
include ordinary relations and at most 3652 degree-seven representatives.
The inequality on top needs a separate characteristic-zero proof. -/
theorem nine {x : Params} (a : AlgebraicIndependent ℚ x)
    (f : R →+* ℂ) (hf : Function.Injective f) (g : R →+* L)
    (T : Matrix H J R) (C : Matrix W (E ⊕ D × J) R)
    (top : (T.map f).rank ≤ (T.map g).rank)
    (cover : validImage (T.map g) (C.map g) = ⊤)
    (evaluate : (W → ℂ) →ₗ[ℂ] A x)
    (words : LinearMap.range evaluate = jointAt x 9)
    (B : Submodule ℂ (A x)) (low : B ≤ jointAt x 7) (small : finrank ℂ B ≤ 3652)
    (rows : ∀ u, repeatTop D E (T.map f) *ᵥ u = 0 → evaluate (C.map f *ᵥ u) ∈ B) :
    GenericCount 4 31392 := by
  let := (length a).1
  have le : jointAt x 9 ≤ B := by
    rw [← words]
    rintro _ ⟨v,rfl⟩
    obtain ⟨u,h,rfl⟩ := show v ∈ validImage (T.map f) (C.map f) from by
      rw [transfer f hf g T C top cover]; trivial
    exact rows u h
  have t : jointAt x 7 ≤ jointAt x 9 :=
    inf_le_inf (increasing_through x (by decide)) le_rfl
  rw [exact_iff_joint a,border a (Submodule.finrank_mono (le.trans low))]
  exact (Submodule.finrank_mono (t.trans le)).trans small

#print axioms stack_rank
#print axioms nine
end SP03.SymRank.Stack
end
