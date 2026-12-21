module
public import SP03.MatchingSeed

/-! The coupled family dominates the space of diagonal data.
Nonsingularity is tested at an exact quadratic witness. -/
@[expose] public section
noncomputable section
namespace SP03.Matching
open Matrix
variable {m n : ℕ}

open Filter Topology

abbrev Param := Idx 2 → ℂ
def unpack {T : Type} (F : ℂ → ℂ → ℂ → ℂ → T) (x : Param) :=
  F (x (.inl 0)) (x (.inl 1)) (x (.inr 0)) (x (.inr 1))

theorem repack (x : Param) : unpack vec x=x := by
  ext i
  rcases i with i|i <;> fin_cases i <;> rfl

def datum (x : Param) := diagonal (unpack seedData x)
def solution (x : Param) := unpack (fun p q s _ => seed p q s) x
def gap (x : Param) := disc (x (.inl 0)) (x (.inl 1)) (x (.inr 0))

theorem matAt {T : Type} [TopologicalSpace T] {x : T} {F : T → ComplexMat m}
    (h : ∀ i j, ContinuousAt (fun t => F t i j) x) : ContinuousAt F x := by
  change ContinuousAt (fun t i j => F t i j) x
  exact continuousAt_pi.mpr (fun i => continuousAt_pi.mpr (h i))

theorem solution_cont {x : Param} (g : gap x ≠ 0) : ContinuousAt solution x := by
  have ca (i : Idx 2) : ContinuousAt (fun y : Param => y i) x :=
    (continuous_apply _).continuousAt
  unfold gap disc at g
  apply matAt
  rintro (i|i) (j|j) <;> fin_cases i <;> fin_cases j <;>
    simp [solution,unpack,seed,disc] <;>
    (repeat' first
      | assumption
      | exact ca _
      | exact continuousAt_const
      | apply ContinuousAt.div
      | apply ContinuousAt.neg
      | apply ContinuousAt.sub
      | apply ContinuousAt.mul)

theorem datum_cont {x : Param} (p : x (.inl 0) ≠ 0) (g : gap x ≠ 0) : ContinuousAt datum x := by
  have ca (i : Idx 2) : ContinuousAt (fun y : Param => y i) x :=
    (continuous_apply _).continuousAt
  unfold gap disc at g
  have h : ContinuousAt (unpack seedData) x := by
    apply continuousAt_pi.mpr
    rintro (i|i) <;> fin_cases i <;>
      simp [unpack,seedData,headData,disc,vec] <;>
      (repeat' first
        | assumption
        | exact ca _
        | exact continuousAt_const
        | apply ContinuousAt.div
        | apply ContinuousAt.inv₀
        | apply ContinuousAt.sub
        | apply ContinuousAt.add
        | apply ContinuousAt.mul)
  apply matAt
  intro i j
  simp only [datum,diagonal_apply]
  split
  · exact continuousAt_pi.mp h i
  · exact continuousAt_const

theorem witness {s : ℂ} (e : s^2= -221) :
    Function.Injective (linOp (datum (vec (-15) 15 s (1/2))) (solution (vec (-15) 15 s (1/2)))) := by
  have a : datum (vec (-15) 15 s (1/2))=Mixed.U0 := by
    change diagonal (seedData (-15) 15 s (1/2))=_
    ext i j
    rcases i with i|i <;> rcases j with j|j <;> fin_cases i <;> fin_cases j <;>
      norm_num [seedData,vec,headData,disc,e,Mixed.U0]
  have b : solution (vec (-15) 15 s (1/2))=Mixed.X0 s := by
    change seed (-15) 15 s = _
    ext i j
    rcases i with i|i <;> rcases j with j|j <;> fin_cases i <;> fin_cases j <;>
      norm_num [seed,disc,e,Mixed.X0]
  rw [a,b]
  exact Mixed.reg0 s e

theorem free_seed :
    ∃ (d : Param) (p q s : ℂ), AlgebraicIndependent ℚ d ∧ p ≠ 0 ∧ q ≠ 0 ∧ s ≠ 0 ∧
      disc p q s ≠ 0 ∧ Good d (seed p q s) := by
  obtain ⟨s,h⟩ := IsAlgClosed.exists_pow_nat_eq (-221:ℂ) (n:=2) (by decide)
  let x := vec (-15) 15 s (1/2)
  have a : x (.inl 0) ≠ 0 := by norm_num [x,vec]
  have b : x (.inl 1) ≠ 0 := by norm_num [x,vec]
  have c : x (.inr 0) ≠ 0 := by
    change s ≠ 0
    rintro rfl
    norm_num at h
  have w : gap x ≠ 0 := by norm_num [gap,x,vec,disc,h]
  have r := near_regular (datum_cont a w) (solution_cont w) (witness h)
  have l : Continuous gap := by unfold gap disc; fun_prop
  obtain ⟨v,i,u,j,k,t,f⟩ := independent_near x
    (((continuous_apply _).continuousAt.eventually_ne a).and
    (((continuous_apply _).continuousAt.eventually_ne b).and
    (((continuous_apply _).continuousAt.eventually_ne c).and
    ((l.continuousAt.eventually_ne w).and r))))
  have g : Good (unpack seedData v) (solution v) := ⟨seed_critical u t _,f⟩
  exact ⟨_,_,_,_,seed_independent (show AlgebraicIndependent ℚ (unpack vec v) by
    rwa [repack]) g,u,j,k,t,g⟩

theorem coupled {d : Param} (a : AlgebraicIndependent ℚ d) :
    ∃ p q s : ℂ, p ≠ 0 ∧ q ≠ 0 ∧ s ≠ 0 ∧ disc p q s ≠ 0 ∧ Good d (seed p q s) := by
  obtain ⟨u,p,q,s,h,b,c,e,t,g⟩ := free_seed
  obtain ⟨f,l⟩ := Series.conjugate h a
  have y : disc (f p) (f q) (f s) = f (disc p q s) := by simp [disc]
  refine ⟨f p,f q,f s,by simpa,by simpa,by simpa,by simpa [y],?_⟩
  have z : (seed p q s).map f = seed (f p) (f q) (f s) := by
    ext i j
    rcases i with i|i <;> rcases j with j|j <;> fin_cases i <;> fin_cases j <;>
      simp [seed,y]
  rw [← z]
  exact transfer f l g

end SP03.Matching
