module
public import SP03.JetFrameCurveFormula

/-! Linearity of the first-velocity differential over the coefficient field. -/
@[expose] public section
noncomputable section
namespace SP03.Series.JetFrame
open Matrix
set_option maxHeartbeats 3600000

variable {K : Type} [Field K] {θ : K}

def Spread (θ : K) (X Y Z : B K) := Z=X+θ • Y

namespace Spread
variable {X Y Z U V W : B K}

theorem zero (θ : K) : Spread θ 0 0 0 := by simp [Spread]

theorem add (x : Spread θ X Y Z) (u : Spread θ U V W) :
    Spread θ (X+U) (Y+V) (Z+W) := by
  unfold Spread at *
  rw [x,u,smul_add]; abel

theorem sub (x : Spread θ X Y Z) (u : Spread θ U V W) :
    Spread θ (X-U) (Y-V) (Z-W) := by
  unfold Spread at *
  rw [x,u,smul_sub]; abel

theorem tr (x : Spread θ X Y Z) : Spread θ Xᵀ Yᵀ Zᵀ := by
  unfold Spread at *
  rw [x,transpose_add,transpose_smul]

theorem neg (x : Spread θ X Y Z) : Spread θ (-X) (-Y) (-Z) := by
  unfold Spread at *
  rw [x,smul_neg]; abel

theorem post (x : Spread θ X Y Z) (A : B K) : Spread θ (X*A) (Y*A) (Z*A) := by
  unfold Spread at *
  rw [x,Matrix.add_mul,Matrix.smul_mul]

theorem pre (x : Spread θ X Y Z) (A : B K) : Spread θ (A*X) (A*Y) (A*Z) := by
  unfold Spread at *
  rw [x,Matrix.mul_add,Matrix.mul_smul]

theorem scale (x : Spread θ X Y Z) (a : K) : Spread θ (a • X) (a • Y) (a • Z) := by
  unfold Spread at *
  rw [x,smul_add,smul_comm θ]

theorem half (x : Spread θ X Y Z) : Spread θ (halfNeg X) (halfNeg Y) (halfNeg Z) :=
  x.neg.scale _

theorem left (x : Spread θ X Y Z) (A : B K) :
    Spread θ (Jet.lyapLeft A X) (Jet.lyapLeft A Y) (Jet.lyapLeft A Z) := by
  unfold Jet.lyapLeft
  apply Spread.scale
  unfold Spread at *
  rw [x]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Jet.lyapNum] <;> ring

theorem right (x : Spread θ X Y Z) (A : B K) :
    Spread θ (Jet.lyapRight A X) (Jet.lyapRight A Y) (Jet.lyapRight A Z) :=
  x.tr.left _
end Spread

structure Plan.SpreadAt (θ : K) (p t w : Plan K) : Prop where
  U : Spread θ p.U t.U w.U
  B₀ : Spread θ p.B₀ t.B₀ w.B₀
  C : Spread θ p.C t.C w.C
  A : Spread θ p.A t.A w.A
  N : Spread θ p.N t.N w.N
  P : Spread θ p.P t.P w.P
  H : Spread θ p.H t.H w.H
  Q : Spread θ p.Q t.Q w.Q
  O : Spread θ p.O t.O w.O
  S : Spread θ p.S t.S w.S
  Z : Spread θ p.Z t.Z w.Z

theorem spread_deriv (D T T₁ : M K) (θ : K) :
    Plan.SpreadAt θ (derivPlan D T) (derivPlan D T₁) (derivPlan D (T + θ • T₁)) := by
  have h (i j) : Spread θ (T i j) (T₁ i j) ((T + θ • T₁) i j) := rfl
  let p := canonical D
  have s := ((h 2 1).add ((h 1 1).pre p.S)).left (D 1 1)
  have z := ((h 1 2).add ((h 1 1).post p.Z)).right (D 1 1)
  have a := (h 2 1).add ((s.post (D 1 1)).add ((h 1 1).pre p.S))
  have n := ((h 1 1).sub ((z.post p.A).add (a.pre p.Z))).tr
  have v := ((h 2 3).sub ((s.post p.Z).add (z.pre p.S))).add
    ((s.post (D 1 3 - p.Z)).add (((h 1 3).sub z).pre p.S))
  exact ⟨((h 0 1).pre k).neg,((h 0 2).pre k).neg,((h 0 3).pre k).neg,a,n,v,
    (h 1 2).add ((z.post p.N).add (n.pre p.Z)),
    ((h 1 3).sub z).sub ((z.post p.P).add (v.pre p.Z)),
    (((h 2 2).add n).add ((s.post (D 1 2)).add ((h 1 2).pre p.S))).half,s,z⟩

theorem Plan.spread_dlin {x y z : Plan K} (p : Plan K) (a : Plan.SpreadAt θ x y z) :
    p.dlin z = p.dlin x + θ • p.dlin y := by
  ext i j : 1
  change Spread θ (p.dlin x i j) (p.dlin y i j) (p.dlin z i j)
  fin_cases i <;> fin_cases j
  · exact Spread.zero θ
  · exact Spread.zero θ
  · exact Spread.zero θ
  · exact Spread.zero θ
  · exact ((a.Z.post p.Uᵀ).add (a.U.tr.pre p.Z)).neg.sub a.B₀.tr
  · exact Spread.zero θ
  · exact Spread.zero θ
  · exact Spread.zero θ
  · exact ((((a.S.post p.Z).add (a.Z.pre p.S)).post p.Uᵀ).add (a.U.tr.pre (p.S*p.Z-1))).add
      ((a.S.post p.B₀ᵀ).add (a.B₀.tr.pre p.S))
  · exact ((a.O.post p.U).add (a.U.pre p.O)).neg
  · exact ((a.O.post p.B₀).add (a.B₀.pre p.O)).neg
  · exact ((a.O.post p.C).add (a.C.pre p.O)).neg
  · exact Spread.zero θ
  · exact (((a.O.tr.post (p.Z*p.A+p.Nᵀ)).add
      ((((a.Z.post p.A).add (a.A.pre p.Z)).add a.N.tr).pre p.Oᵀ)).neg.add a.P.tr).pre k
  · exact (a.Q.tr.sub ((a.O.tr.post (p.H-p.Z*p.N)).add
      ((a.H.sub ((a.Z.post p.N).add (a.N.pre p.Z))).pre p.Oᵀ))).pre k
  exact ((a.O.tr.post (p.Z-p.Z*p.P-p.Q)).add
      (((a.Z.sub ((a.Z.post p.P).add (a.P.pre p.Z))).sub a.Q).pre p.Oᵀ)).pre k

theorem linearDeriv_add_smul (D T T₁ : M K) (θ : K) :
    linearDeriv D (T + θ • T₁) = linearDeriv D T + θ • linearDeriv D T₁ :=
  Plan.spread_dlin _ (spread_deriv D T T₁ θ)

end SP03.Series.JetFrame
end
