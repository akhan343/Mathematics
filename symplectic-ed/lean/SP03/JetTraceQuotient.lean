module
public import SP03.JetTraceBlock

/-! Two exact factorizations and their normalized angular quotients. -/
@[expose] public section
noncomputable section
namespace SP03.Series.JetFrame
open Matrix JetFrame
set_option maxHeartbeats 3500000

variable {K : Type} [Field K]
theorem tGap_add (X Y : B K) : tGap (X+Y) = tGap X + tGap Y := by
  simp only [tGap,Matrix.add_apply]
  abel

theorem tLeft_scale (P V : M K) (s : K) : tLeft P (s • V) = s * tLeft P V := by
  simp [tLeft,tGap,adjugate_fin_two,Matrix.mul_apply,Fin.sum_univ_two]
  ring

theorem tLeft_scale_left (P V : M K) (s : K) : tLeft (s • V) P = s * tLeft V P := by
  simp [tLeft,tGap,mul_sub]

def tNum (P T V : M K) := tLeft P V + tLeft V P + tLeft T T

theorem tLeft_fact (P T V : M K) (s : K) (h : tLeft P P=0) (e : tLeft P T+tLeft T P=0) :
    tLeft (P+s • (T+s • V)) (P+s • (T+s • V)) = s^2 * tNum P (T+s • V) V := by
  rw [tLeft_add_left,tLeft_add,tLeft_scale,tLeft_scale_left,tLeft_add,tLeft_scale,
    tLeft_add,tLeft_scale,tLeft_add_left _ T (s • V),tLeft_scale_left,h]
  unfold tNum
  linear_combination s * e

theorem tLeft_const (P T : M ℂ) : tLeft (putM P) (putM T) = DiagPole.cst (tLeft P T) := by
  change tGap (putB (P 2 1) * (putB (T 1 1)).adjugate) = _
  rw [show (putB (T 1 1)).adjugate = putB (T 1 1).adjugate from
    Matrix.ext fun i j => by
      fin_cases i <;> fin_cases j <;> simp [putB,adjugate_fin_two]]
  rw [← map_mul,tLeft,tGap,tGap,map_sub]
  rfl

def TriM (X : M F) (P T V : M ℂ) := ∀ i j, TriB (X i j) (P i j) (T i j) (V i j)
namespace TriM
variable {X Y : M F} {P T V D E H : M ℂ}

theorem put (P : M ℂ) : TriM (putM P) P 0 0 := fun i j => TriB.const (P i j)
theorem cons (h : TriM X P T V) (D : M ℂ) :
    TriM (putM D + parameter • X) D P T := by
  intro i j
  change TriB (putB (D i j) + parameter • X i j) _ _ _
  simpa only [add_zero,zero_add] using (TriB.const (D i j)).add (h i j).step

theorem left (h : TriM X P T V) (l : TriM Y D E H) :
    Tri (tLeft X Y) (tLeft P D) (tLeft T D+tLeft P E) (tLeft V D+tLeft T E+tLeft P H) := by
  simpa only [tLeft,tGap_add] using ((h 2 1).mul (l 1 1).adj).gap

theorem right (h : TriM X P T V) (l : TriM Y D E H) :
    Tri (tRight X Y) (tRight P D) (tRight T D+tRight P E) (tRight V D+tRight T E+tRight P H) := by
  simpa only [tRight,tGap_add] using ((h 1 1).adj.mul (l 1 2)).gap

end TriM

def tStep₂ (V W Y : M ℂ) := putM V + parameter • (putM W + parameter • putM Y)
def tStep₁ (T V W Y : M ℂ) := putM T + parameter • tStep₂ V W Y

theorem sweep_eq (P T V W Y : M ℂ) :
    tSweep P T V W Y = putM P + parameter • tStep₁ T V W Y := by
  simp only [tSweep,tStep₁,tStep₂,smul_add,smul_smul,← pow_succ',← sq,add_assoc]
  rfl

theorem steps (P T V W Y : M ℂ) : TriM (tSweep P T V W Y) P T V ∧
    TriM (tStep₁ T V W Y) T V W ∧ TriM (tStep₂ V W Y) V W Y := by
  have j := ((TriM.put Y).cons W).cons V
  rw [sweep_eq]
  exact ⟨(j.cons T).cons P,j.cons T,j⟩

def alphaSeries (P T V W Y : M ℂ) :=
  -tNum (putM P) (tStep₁ T V W Y) (tStep₂ V W Y) / (tStep₁ T V W Y 1 1).trace
def betaSeries (P T V W Y : M ℂ) :=
  -tRight (tSweep P T V W Y) (tSweep P T V W Y) / (tStep₁ T V W Y 1 1).trace

theorem quotients (P T V W Y : M ℂ) (ht' : (T 1 1).trace≠0) :
    (∃ c, Tri (alphaSeries P T V W Y) (tAlpha P T V) (tAlpha' P T V W) c) ∧
    Tri (betaSeries P T V W Y) (tBeta P T) (tBeta' P T V) (tBeta'' P T V W) := by
  obtain ⟨p,t,v⟩ := steps P T V W Y
  have r := (t 1 1).trace
  have u := ((((TriM.put P).left v).add (v.left (TriM.put P))).add (t.left t)).neg.div r ht'
  simp only [tLeft_zero_left,tLeft_zero,zero_add,add_zero] at u
  exact ⟨⟨_,u⟩,(p.right p).neg.div r ht'⟩

#print axioms quotients

end SP03.Series.JetFrame
end
