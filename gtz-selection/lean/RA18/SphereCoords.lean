module
public import RA18.SphereDomain
@[expose] public section

/-! Coefficients in a maximizing row basis. -/
open Matrix Finset RA18.NearTetra
noncomputable section
namespace RA18.Sphere
set_option maxHeartbeats 1400000
set_option linter.style.longLine false

def e (i : Idx) : Vec := Pi.single i 1

def form (M : Mat) (l u : Vec) := l ⬝ᵥ (M *ᵥ u)
def quad (M : Mat) (v : Vec) := form M v v
def score (v : Vec) := ((1 : Vec) ⬝ᵥ v)^2
def realRow (B : Mat) (v : Vec) := Bᵀ *ᵥ v
def testRow (B : Mat) (l : Vec) := B⁻¹ *ᵥ l

structure Coords (A : Rows) (w : Weights) (a b c : Vec) (x y z : ℝ)
    (σ : Equiv.Perm Six) (p : Idx → Vec) : Prop extends Base A w a b c x y z where
  basis : ∀ i : Idx, tri a b c i = A (σ (.inl i)) ∨ tri a b c i = -A (σ (.inl i))
  other : ∀ i : Idx, A (σ (.inr i)) = realRow (tri a b c) (p i)

variable {A : Rows} {w : Weights} {a b c : Vec} {x y z : ℝ}
    {σ : Equiv.Perm Six} {p : Idx → Vec}

lemma Base.unit (h : Base A w a b c x y z) : IsUnit (tri a b c).det := by
  apply isUnit_iff_ne_zero.mpr
  intro he
  have hv := h.lo
  rw [Vol,he] at hv
  norm_num at hv

lemma Base.gram (h : Base A w a b c x y z) :
    G x y z=tri a b c*(tri a b c)ᵀ := by
  have hu : a ⬝ᵥ a=1 := h.ma.unit h.bad.unit
  have hv : b ⬝ᵥ b=1 := h.mb.unit h.bad.unit
  have hw : c ⬝ᵥ c=1 := h.mc.unit h.bad.unit
  have hba : b ⬝ᵥ a= -x := (dotProduct_comm _ _).trans h.ab
  have hca : c ⬝ᵥ a= -y := (dotProduct_comm _ _).trans h.ac
  have hcb : c ⬝ᵥ b= -z := (dotProduct_comm _ _).trans h.bc
  ext i j
  fin_cases i <;> fin_cases j
  · exact hu.symm
  · exact h.ab.symm
  · exact h.ac.symm
  · exact hba.symm
  · exact hv.symm
  · exact h.bc.symm
  · exact hca.symm
  · exact hcb.symm
  · exact hw.symm

lemma Base.basis_id (h : Base A w a b c x y z) :
    ∃ σ : Equiv.Perm Six, ∀ i : Idx, tri a b c i = A (σ (.inl i)) ∨ tri a b c i = -A (σ (.inl i)) := by
  obtain ⟨i,hi⟩ := h.ma
  obtain ⟨j,hj⟩ := h.mb
  obtain ⟨k,hk⟩ := h.mc
  have he : Vol a b c = Vol (A i) (A j) (A k) := by
    rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;> rcases hk with rfl|rfl <;>
      simp [Vol,tri,det_fin_three] <;> ring
  have hn : (tri (A i) (A j) (A k)).det ≠ 0 := by
    intro hz
    have hv := h.lo
    rw [he,Vol,hz] at hv
    norm_num at hv
  let f : Idx → Six := ![i,j,k]
  have hrow (l : Idx) : (tri (A i) (A j) (A k)) l=A (f l) := by fin_cases l <;> rfl
  have hf : Function.Injective f := by
    intro l m hlm
    by_contra hl
    exact hn (Matrix.det_zero_of_row_eq hl (by rw [hrow,hrow,hlm]))
  obtain ⟨τ,ht⟩ := Equiv.Perm.exists_extending_pair (Sum.inl : Idx → Six) f Sum.inl_injective hf
  refine ⟨τ,fun l => ?_⟩
  rw [ht]
  fin_cases l
  · exact hi
  · exact hj
  · exact hk

theorem Base.coordinates (h : Base A w a b c x y z) :
    ∃ σ p, Coords A w a b c x y z σ p := by
  obtain ⟨τ,hτ⟩ := h.basis_id
  let f := fun i : Idx => (tri a b c)ᵀ⁻¹ *ᵥ A (τ (.inr i))
  refine ⟨τ,f,h,hτ,fun i => ?_⟩
  unfold realRow f
  rw [mulVec_mulVec,mul_nonsing_inv _ (by rw [det_transpose]; exact h.unit),one_mulVec]

lemma Base.metric (h : Base A w a b c x y z) (l u : Vec) :
    form (H x y z) l u=testRow (tri a b c) l ⬝ᵥ testRow (tri a b c) u := by
  unfold form H testRow
  rw [h.gram,Matrix.mul_inv_rev,← transpose_nonsing_inv,← mulVec_mulVec,
    dotProduct_mulVec,vecMul_transpose]

lemma Base.primal (h : Base A w a b c x y z) (l u : Vec) :
    form (G x y z) l u=realRow (tri a b c) l ⬝ᵥ realRow (tri a b c) u := by
  unfold form realRow
  rw [h.gram,← mulVec_mulVec,dotProduct_mulVec,← mulVec_transpose]

lemma Base.dual (h : Base A w a b c x y z) (l v : Vec) :
    testRow (tri a b c) l ⬝ᵥ realRow (tri a b c) v=l ⬝ᵥ v := by
  unfold realRow testRow
  rw [dotProduct_mulVec,vecMul_transpose,mulVec_mulVec,mul_nonsing_inv _ h.unit,one_mulVec]

lemma Base.pivot_eval (h : Base A w a b c x y z) (l : Vec) (i : Idx) :
    testRow (tri a b c) l ⬝ᵥ (tri a b c i)=l i := by
  rw [dotProduct_comm]
  change (tri a b c *ᵥ ((tri a b c)⁻¹ *ᵥ l)) i=_
  rw [mulVec_mulVec,mul_nonsing_inv _ h.unit,one_mulVec]

lemma Base.pivot_dot (h : Base A w a b c x y z) (v : Vec) (i : Idx) :
    tri a b c i ⬝ᵥ realRow (tri a b c) v=(G x y z *ᵥ v) i := by
  rw [h.gram,← mulVec_mulVec]; rfl

lemma Coords.residual (h : Coords A w a b c x y z σ p) (i : Idx) :
    Members A (realRow (tri a b c) (p i)) := ⟨_,Or.inl (h.other i).symm⟩

lemma Coords.fixed (h : Coords A w a b c x y z σ p) (i : Idx) :
    Members A (tri a b c i) := ⟨_,h.basis i⟩

lemma Coords.normal (h : Coords A w a b c x y z σ p) (i : Idx) : quad (G x y z) (p i)=1 := by
  rw [quad,h.primal]
  exact (h.residual i).unit h.bad.unit

def d₀ (w : Weights) (σ : Equiv.Perm Six) (i : Idx) := w (σ (.inl i))
def d₁ (w : Weights) (σ : Equiv.Perm Six) (i : Idx) := w (σ (.inr i))

lemma Coords.total (h : Coords A w a b c x y z σ p) :
    (∑ i, d₀ w σ i)+(∑ i, d₁ w σ i)=3 := by
  have ht := h.bad.iso.total
  rw [← Equiv.sum_comp σ w,Fintype.sum_sum_type] at ht
  exact ht

theorem Coords.covariance (h : Coords A w a b c x y z σ p) (l u : Vec) :
    form (H x y z) l u =
      (∑ i, d₀ w σ i * (l i * u i)) +
      (∑ i, d₁ w σ i * ((l ⬝ᵥ p i)*(u ⬝ᵥ p i))) := by
  rw [h.metric,← h.bad.iso.dot,← Equiv.sum_comp σ, Fintype.sum_sum_type]
  congr 1
  · refine sum_congr rfl fun i _ => ?_
    have e1 := h.pivot_eval l i
    have e2 := h.pivot_eval u i
    rw [← e1,← e2]
    rcases h.basis i with h'|h' <;> rw [h']
    · rfl
    · simp only [dotProduct_neg,neg_mul,mul_neg,neg_neg]; rfl
  · refine sum_congr rfl fun i _ => ?_
    rw [h.other,h.dual,h.dual]
    rfl

#print axioms Base.coordinates
#print axioms Coords.covariance
end RA18.Sphere
