module
public import SP03.FlowArcTransit

/-! Realizing a tangent vector by a polynomial loop of degree at most 32. -/
@[expose] public section
noncomputable section
namespace SP03.Series.DiagPhase.PolynomialArc
open Matrix Gauge.Plane.Pole AlgBridge DiagonalLoss Triple.Census Triple.FourSplit
set_option maxHeartbeats 2500000

def Loop (H : M) (n : ℕ) := ∃ P : HF, Sp P ∧ Jet P 1 H ∧ Ends n P 1

theorem Loop.plus {H K : M} {n k : ℕ} (h : Loop H n) (b : Loop K k) : Loop (H+K) (n+k) := by
  obtain ⟨P,p,u,v⟩ := h
  obtain ⟨Q,q,r,s⟩ := b
  refine ⟨P*Q,product_sp p q,?_,?_⟩
  · simpa only [Matrix.one_mul,Matrix.mul_one] using u.mul r
  simpa only [Matrix.one_mul] using v.mul s

theorem Loop.sum {ι : Type} [DecidableEq ι] (s : Finset ι) (u : ι → M)
    (a : ∀ i, Loop (u i) 4) : Loop (∑ i ∈ s, u i) (4*s.card) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty,Finset.card_empty,mul_zero]
    exact ⟨1,by simp [Sp],by simpa only [put_id] using Jet.const (1:M),Ends.id⟩
  | @insert i s w ih =>
    rw [Finset.sum_insert w,Finset.card_insert_of_notMem w,show 4*(s.card+1)=4+4*s.card by omega]
    exact (a i).plus ih

def pair (A : M) (i : Idx 4) : M :=
  rankOne (Pi.single i 1 + A.row i) (1/4) + rankOne (Pi.single i 1 - A.row i) (-(1/4))

theorem decompose {A : M} (e : Aᵀ = A) : ∑ i, pair A i = A*J := by
  simp only [pair,rankOne,← Matrix.smul_mul,← Matrix.add_mul,← Finset.sum_mul]
  congr 1
  ext j k
  rw [Matrix.sum_apply]
  have v : A k j = A j k := congrArg (fun R : M => R j k) e
  trans ∑ i : Idx 4, ((if i=j then A i k/2 else 0)+(if i=k then A i j/2 else 0))
  · apply Finset.sum_congr rfl
    intro i _
    simp only [Matrix.add_apply,Matrix.smul_apply,vecMulVec_apply,smul_eq_mul,Pi.add_apply,
        Pi.sub_apply,Pi.single_apply,row_apply,eq_comm (a:=j) (b:=i),eq_comm (a:=k) (b:=i)]
    split_ifs <;> ring
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true,v]
  ring

theorem loop {H : M} (h : lie H) : Loop H 32 := by
  let A := -(H*J)
  have e : Aᵀ=A := by
    obtain ⟨Z,t,rfl⟩ := lie_iff.mp h
    simp only [A,J,transpose_neg,transpose_mul,std_transpose,t,Matrix.neg_mul,Matrix.mul_neg,
      neg_neg,Matrix.mul_assoc]
  have f : A*J=H := by
    rw [show A=-(H*J) from rfl,Matrix.neg_mul,Matrix.mul_assoc,J,std_square,
      Matrix.mul_neg,Matrix.mul_one,neg_neg]
  have p (i : Idx 4) : Loop (pair A i) 4 :=
    Loop.plus (n:=2) (k:=2) (loop_motion _ _) (loop_motion _ _)
  have t := Loop.sum Finset.univ (pair A) p
  rw [decompose e,f,show 4*(Finset.univ : Finset (Idx 4)).card = 32 by decide] at t
  exact t

end SP03.Series.DiagPhase.PolynomialArc
end
