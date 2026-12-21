module
public import SP03.TripleMirror
public import SP03.TripleIndependent
public import SP03.Triple0
public import SP03.Triple1
public import SP03.Triple2
public import SP03.Triple3

/-! Four symmetric solutions at the same algebraically independent
diagonal. An entry of each one distinguishes it from the other three. -/
@[expose] public section
noncomputable section
namespace SP03.Triple
open Matrix PrimeLift PrimeFiber Matching

abbrev first : I := .inl 0
def seeds : Fin 4 → M := ![pt0,pt1,pt2,pt3]
theorem seed_simple (i : Fin 4) : Simple target (seeds i) := by
  fin_cases i
  · exact simple0
  · exact simple1
  · exact simple2
  · exact simple3

set_option maxHeartbeats 2000000 in
theorem seed_shape (i : Fin 4) : (seeds i)ᵀ=seeds i ∧ mirror (seeds i)=seeds i ∧
    ∀ j : Fin 2, seeds i first (.inl j.succ) ≠ 0 := by
  have h : ∀ i, same (seeds i)ᵀ (seeds i) = true ∧
      all (fun a => all (fun b => decide ((parity F a * seeds i a b)*parity F b=seeds i a b)))=true ∧
      ∀ j : Fin 2, seeds i first (.inl j.succ) ≠ 0 := by decide +kernel
  refine ⟨identical (h i).1,Matrix.ext fun a b => ?_,(h i).2.2⟩
  rw [mirror,Matrix.mul_diagonal,Matrix.diagonal_mul]
  exact of_decide_eq_true (each (each (h i).2.1 a) b)

theorem seed_inj : Function.Injective (fun i => seeds i first first) := by
  intro i j
  exact (show ∀ i j, seeds i first first=seeds j first first → i=j by decide +kernel) i j

def Plain (X : ComplexMat 3) : Prop := ∀ j : Fin 2,
  X first (.inl j.succ) ≠ 0 ∧ X first (.inr j.succ) = 0 ∧
    X (.inl j.succ) first=X first (.inl j.succ) ∧ X (.inr j.succ) first=0

abbrev D := I → ℂ
theorem independent_four :
    ∃ d : D, AlgebraicIndependent ℚ d ∧ ∃ Z : Fin 4 → ComplexMat 3,
      Function.Injective (fun i => Z i first first) ∧ ∀ i, Good d (Z i) ∧ Plain (Z i) := by
  obtain ⟨u,j,g,inj,a,r⟩ := lift_data values
  have eq : (red 17).mapMatrix (diagonal u) = g.mapMatrix target := by
    rw [target,RingHom.mapMatrix_apply,RingHom.mapMatrix_apply,diagonal_map (map_zero _),
      diagonal_map (map_zero _),funext r]
  have se (i) : Simple ((red 17).mapMatrix (diagonal u)) (g.mapMatrix (seeds i)) := by
    rw [eq]
    exact map_simple _ g.injective (seed_simple i)
  choose X res using fun i => (full_lift (U:=diagonal u) (X:=g.mapMatrix (seeds i)) (se i)).exists
  let Z i := j.mapMatrix (X i)
  have trans (i) (k : I) : red 17 (X i first k) = g (seeds i first k) :=
    congrArg (fun A : Mat 3 (PrimeFiber.k 17) => A first k) (res i).1
  refine ⟨_,a,Z,?_,fun i => ?_⟩
  · intro i l h
    have e : X i first first = X l first first := inj h
    apply seed_inj
    apply g.injective
    change g (seeds i first first) = g (seeds l first first)
    rw [← trans,← trans,e]
  have det : (jac ((red 17).mapMatrix (diagonal u)) ((red 17).mapMatrix (X i))).det ≠ 0 := by
    rw [(res i).1]; exact (se i).2
  have sj := map_simple j inj (U:=diagonal u) (X:=X i) ⟨(res i).2,nonzero_det _ det⟩
  have q : j.mapMatrix (diagonal u)=diagonal (j ∘ u) := diagonal_map (map_zero j)
  rw [q] at sj
  obtain ⟨t,m⟩ := sym_lift j inj (res i).2 det (by
    rw [(res i).1]; exact congrArg g.mapMatrix (seed_shape i).1)
    (by rw [(res i).1,← mirror_map,(seed_shape i).2.1])
  refine ⟨complex_point sj,fun l => ?_⟩
  have v : Z i first (.inl l.succ) ≠ 0 := by
    intro z
    have e : X i first (.inl l.succ) = 0 := inj (z.trans (map_zero j).symm)
    exact (seed_shape i).2.2 l (g.injective (by rw [← trans,e,map_zero,map_zero]))
  have w : Z i first (.inr l.succ)=0 := by
    have z := congrArg (fun A : ComplexMat 3 => A first (.inr l.succ)) m
    simp [mirror,parity,first] at z
    exact add_self_eq_zero.mp (eq_neg_iff_add_eq_zero.mp z.symm)
  have b (k : I) : Z i k first=Z i first k :=
    congrArg (fun A : ComplexMat 3 => A first k) t
  exact ⟨v,w,b _,(b _).trans w⟩

theorem four {d : D} (a : AlgebraicIndependent ℚ d) :
    ∃ Z : Fin 4 → ComplexMat 3, Function.Injective (fun i => Z i first first) ∧
      ∀ i, Good d (Z i) ∧ Plain (Z i) := by
  obtain ⟨u,v,X,l,h⟩ := independent_four
  obtain ⟨f,e⟩ := Series.conjugate v a
  refine ⟨fun i => (X i).map f,f.injective.comp l,fun i => ⟨transfer f e (h i).1,fun j => ?_⟩⟩
  obtain ⟨b,c,r,t⟩ := (h i).2 j
  simp only [Matrix.map_apply,b,c,r,t,map_zero,map_ne_zero_iff _ f.injective,
    ne_eq,not_false_eq_true,and_self]

end SP03.Triple
