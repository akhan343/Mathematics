module
public import SP03.FlowArcShear

/-! Matching the eight columns using at most sixteen quadratic transvections. -/
@[expose] public section
noncomputable section
namespace SP03.Series.DiagPhase.PolynomialArc
open Matrix Gauge.Plane.Pole AlgBridge DiagonalLoss Triple.Census Triple.FourSplit
set_option maxHeartbeats 2500000

variable {A B X : M} {n : ℕ}

def Carry (X A : M) (n : ℕ) := ∃ P : HF, Sp P ∧ Jet P X 0 ∧ Ends n P A

theorem Carry.widen (h : Carry X A n) {k : ℕ} (u : n ≤ k) : Carry X A k := by
  obtain ⟨P,p,j,e⟩ := h
  exact ⟨P,p,j,e.widen u⟩

theorem Carry.slide_step (h : Carry X A n) (x : Vec 4) (c : ℂ) :
    Carry X (slide A x c) (n+2) := by
  obtain ⟨P,p,j,e⟩ := h
  obtain ⟨Q,q,l,u⟩ := square_motion x c
  refine ⟨Q*P,product_sp q p,?_,?_⟩
  · simpa only [Matrix.one_mul,Matrix.zero_mul,add_zero] using l.mul j
  rw [← shear,add_comm n]
  exact u.mul e

def MatchColumn (A B C : M) (i : Idx 4) :=
    Sp C ∧ C.col i = B.col i ∧ ∀ j, A.col j = B.col j → C.col j = B.col j

theorem one_step (a : Sp A) (b : Sp B) (h : Carry X A n) (i : Idx 4)
    (ne : SP03.form (B.col i) (A.col i) ≠ 0) :
    ∃ C, MatchColumn A B C i ∧ Carry X C (n+2) := by
  let d := B.col i - A.col i
  let c := (SP03.form d (A.col i))⁻¹
  refine ⟨_,⟨slide_sp a d c,?_,?_⟩,h.slide_step d c⟩
  · have z : SP03.form d (A.col i) ≠ 0 := by
      rwa [show d = _ from rfl,form_sub_left,form_self,sub_zero]
    rw [slide_col,inv_mul_cancel₀ z,one_smul,add_sub_cancel]
  intro j hj
  rw [slide_col,difference_fixes a b i j hj,mul_zero,zero_smul,add_zero,hj]

theorem two_steps (a : Sp A) (b : Sp B) (h : Carry X A n) (i : Idx 4) :
    ∃ C, MatchColumn A B C i ∧ Carry X C (n+4) := by
  by_cases l : A.col i = B.col i
  · exact ⟨A,⟨a,l,fun _ e => e⟩,h.widen (by omega)⟩
  by_cases z : SP03.form (B.col i) (A.col i) = 0
  · obtain ⟨w,fix,k,r⟩ := find_direction a b i l
    have nz : SP03.form (B.col i) ((slide A w 1).col i) ≠ 0 := by
      rw [slide_col,form_add_right,form_smul_right,z,zero_add,one_mul,form_flip (B.col i)]
      exact mul_ne_zero k (neg_ne_zero.mpr r)
    obtain ⟨C,⟨p,q,v⟩,t⟩ := one_step (slide_sp a w 1) b (h.slide_step w 1) i nz
    refine ⟨C,⟨p,q,fun j e => v j ?_⟩,t⟩
    rw [slide_col,fix j e,mul_zero,zero_smul,add_zero,e]
  obtain ⟨C,p,q⟩ := one_step a b h i z
  exact ⟨C,p,q.widen (by omega)⟩

theorem transit (x : Sp X) (b : Sp B) : Carry X B 32 := by
  have partial_match (s : Finset (Idx 4)) :
      ∃ A : M, Sp A ∧ Carry X A (4*s.card) ∧ ∀ j ∈ s, A.col j = B.col j := by
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨X,x,⟨datum X,put_sp x,Jet.const X,(Ends.constant X).widen (Nat.zero_le _)⟩,
        fun i u => by simp at u⟩
    | @insert i s u ih =>
      obtain ⟨A,a,h,t⟩ := ih
      obtain ⟨C,⟨p,j,v⟩,k⟩ := two_steps a b h i
      refine ⟨C,p,k.widen (by rw [Finset.card_insert_of_notMem u]; omega),?_⟩
      intro l e
      rcases Finset.mem_insert.mp e with rfl|f
      · exact j
      exact v l (t l f)
  obtain ⟨A,_,p,j⟩ := partial_match Finset.univ
  have e : A=B := Matrix.ext fun i k => congrFun (j k (Finset.mem_univ k)) i
  subst A
  exact p.widen (by decide)

end SP03.Series.DiagPhase.PolynomialArc
end
