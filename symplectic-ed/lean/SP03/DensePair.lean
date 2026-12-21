module
public import SP03.DenseLift

/-! Two mixed points of each symmetry type at every independent diagonal. -/
@[expose] public section
noncomputable section
namespace SP03.Triple.Dense
open Matrix PrimeLift PrimeFiber Matching

def Pattern (t : Bool) (X : ComplexMat 3) :=
  (∀ j, X first (top j)≠0 ∧ X (top j) first=X first (top j)) ∧
  X first (bot 0)≠0 ∧ X (bot 0) first=if t then -X first (bot 0) else X first (bot 0)

def Pair (t : Bool) (d : D) (Z : Bool → ComplexMat 3) :=
  Function.Injective (fun i => Z i first (bot 0)) ∧
  (∀ i j, Z i first (top j)=Z false first (top j)) ∧
  ∀ i, Good d (Z i) ∧ Pattern t (Z i)

theorem independent (t : Bool) :
    ∃ d : D, AlgebraicIndependent ℚ d ∧ ∃ Z, Pair t d Z := by
  obtain ⟨u,j,g,inj,a,r⟩ := lift_data (vals t)
  have eq : (red 17).mapMatrix (diagonal u) = g.mapMatrix (diagonal (vals t)) := by
    rw [RingHom.mapMatrix_apply,RingHom.mapMatrix_apply,diagonal_map (map_zero _),
      diagonal_map (map_zero _),funext r]
  have se (i) : Simple ((red 17).mapMatrix (diagonal u)) (g.mapMatrix (points t i)) := by
    rw [eq]
    exact map_simple _ g.injective (simple t i)
  choose X res using fun i =>
    (full_lift (U:=diagonal u) (X:=g.mapMatrix (points t i)) (se i)).exists
  let Z i := j.mapMatrix (X i)
  have trans (i) (k : I) : red 17 (X i first k) = g (points t i first k) :=
    congrArg (fun A : Mat 3 (PrimeFiber.k 17) => A first k) (res i).1
  have det (i) : (jac ((red 17).mapMatrix (diagonal u)) ((red 17).mapMatrix (X i))).det ≠ 0 := by
    rw [(res i).1]; exact (se i).2
  refine ⟨_,a,Z,?_,?_,?_⟩
  · intro i l h
    have e : X i first (bot 0) = X l first (bot 0) := inj h
    apply seed_injective t
    apply g.injective
    change g (points t i first (bot 0)) = g (points t l first (bot 0))
    rw [← trans,← trans,e]
  · intro i k
    cases i
    · rfl
    have z : mirror (X false) = X true := by
      refine PrimeFiber.unique (res true).2 (mirror_eqs u (res false).2) ?_ (det _)
      rw [mirror_map,(res false).1,(res true).1,flip t true,ite_eq_left rfl,mirror_map]
    change j (X true first (top k))=j (X false first (top k))
    rw [← z]
    simp [mirror,Matrix.diagonal_mul,Matrix.mul_diagonal,first,top,parity]
  intro i
  have sj := map_simple j inj (U:=diagonal u) (X:=X i)
    ⟨(res i).2,nonzero_det _ (det i)⟩
  have q : j.mapMatrix (diagonal u)=diagonal (j ∘ u) := diagonal_map (map_zero j)
  rw [q] at sj
  have y : reflect t (Z i)=Z i := symmetries j inj (res i).2 (det _) (by
    rw [(res i).1,← reflect_map,(shape t i).1])
  have nz (k : I) (v : points t i first k≠0) : Z i first k ≠ 0 := by
    intro z
    have e : X i first k = 0 := inj (z.trans (map_zero j).symm)
    exact v (g.injective (by rw [← trans,e,map_zero,map_zero]))
  refine ⟨complex_point sj,fun k => ⟨nz _ ((shape t i).2.1 k),?_⟩,nz _ (shape t i).2.2.1,?_⟩
  · have w := congrArg (fun A => A (top k) first) y.symm
    cases t <;> simpa [reflect,mirror,parity,top,first] using w
  · have w := congrArg (fun A => A (bot 0) first) y.symm
    cases t <;> simpa [reflect,mirror,parity,bot,first] using w

theorem pair {d : D} (a : AlgebraicIndependent ℚ d) (t : Bool) : ∃ Z, Pair t d Z := by
  obtain ⟨u,v,X,l,c,h⟩ := independent t
  obtain ⟨f,e⟩ := Series.conjugate v a
  refine ⟨fun i => (X i).map f,f.injective.comp l,fun i j => congrArg f (c i j),
    fun i => ⟨transfer f e (h i).1,?_⟩⟩
  obtain ⟨y,o,b⟩ := (h i).2
  refine ⟨fun j => ?_,?_,?_⟩
  · simp [Matrix.map_apply,(y j).2,ne_eq,map_eq_zero_iff f f.injective,(y j).1]
  · simp [Matrix.map_apply,ne_eq,map_eq_zero_iff f f.injective,o]
  · cases t <;> simp [Matrix.map_apply,b]
end SP03.Triple.Dense
