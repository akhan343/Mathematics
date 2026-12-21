module
public import SP03.DirectionLift
public import SP03.CentreDirections

/-! Integration of data directions by exact arcs in the conormal incidence.
The same transverse equation applies along a whole supported orbit path. -/
@[expose] public section
noncomputable section
namespace SP03.Series
open Matrix
variable {m d r : ℕ} {A B N Z W X : ComplexMat m}

def velocity (A B N Z W : ComplexMat m) :=
  A*Z + Z*Bᵀ + (N + (sharp A)ᵀ*W + W*sharp B)

theorem velocity_along (a : feasible A) (b : feasible B)
    (w : incident Z W) (n : incident Z N) (z : Z.rank=r) :
    along (Z+W) Z (velocity A B N Z W) r := by
  obtain ⟨P,p,e,g⟩ := a
  obtain ⟨Q,q,f,h⟩ := b
  let T := fun t => P t * Z + (Z + t • (P t * Z)) * (Q t)ᵀ
  let L := fun t => N + (sharp (P t))ᵀ * (W+t • N)
  let R := fun t => L t + (W+t • L t) * sharp (Q t)
  have pq : PolyMat (fun t => (Q t)ᵀ) := fun i j => q j i
  have pp : PolyMat (fun t => (sharp (P t))ᵀ) := fun i j => sharp_path p j i
  have l : PolyMat L := (PolyMat.const N).add
    (pp.mul ((PolyMat.const W).add (PolyMat.smul .var (.const N))))
  have j : PolyMat R := l.add (((PolyMat.const W).add (PolyMat.smul .var l)).mul (sharp_path q))
  have s := p.mul (.const Z)
  have u : PolyMat T := s.add (((PolyMat.const Z).add (PolyMat.smul .var s)).mul pq)
  refine ⟨_,_,u.add j,(PolyMat.const Z).add (PolyMat.smul .var u),
    by simp [T,L,R,e,f,velocity],by simp,fun t => ?_⟩
  have α : carry (1+t • P t) (1+t • Q t) Z = Z+t • T t := by
    rw [carry,transpose_add,transpose_one,transpose_smul,Matrix.add_mul,one_mul,
      Matrix.smul_mul,Matrix.mul_add,mul_one,Matrix.mul_smul]
    simp only [T,smul_add,add_assoc]
  have β : covary (1+t • P t) (1+t • Q t) (W+t • N) = W+t • R t := by
    rw [covary,sharp_add,sharp_add,sharp_one,sharp_smul,sharp_smul,transpose_add,transpose_one,
      transpose_smul,Matrix.add_mul,one_mul,Matrix.smul_mul,Matrix.mul_add,mul_one,Matrix.mul_smul]
    simp only [R,L,smul_add,add_assoc]
  have j₀ : incident Z (W+t • N) := by simpa only [one_smul] using w.combo n 1 t
  have y := j₀.move (g t) (h t)
  rw [α,β] at y
  refine ⟨incident_iff.mpr ?_,by rw [← α,carry_rank (g t) (h t),z]⟩
  rw [smul_add t (T t) (R t),show Z+W+(t • T t+t • R t)-(Z+t • T t) = W+t • R t by abel]
  exact y

def orbitPath (G : ℂ → ComplexMat m) := PolyMat G ∧ G 0 = 1 ∧ ∀ s, Sp (G s)

theorem covary_poly {G H : ℂ → ComplexMat m} (g : PolyMat G) (h : PolyMat H) (N : ComplexMat m) :
    PolyMat fun s => covary (G s) (H s) N :=
  ((PolyMat.mul (A:=fun s => (sharp (G s))ᵀ) (fun i j => sharp_path g j i) (.const N))).mul
      (sharp_path h)

theorem orbit_initial {k : Mask m} {b : Table m d}
    (eq : ∀ U Z D, supported k U → along U Z D r →
        readTable b (overlay k U D) (value U Z) = 0)
    (x : incident X 0) (re : bar X = X) (rank : X.rank = r)
    {G H Z W : ℂ → ComplexMat m} (g : orbitPath G) (h : orbitPath H)
    (z : ∀ s, Z s = carry (G s) (H s) X) (w : PolyMat W) (o : W 0 = 0)
    (a : ∀ s, incident (Z s) (W s)) (l : ∀ s, supported k (Z s+W s)) (D : ComplexMat m) :
    readTable b (overlay k (Z 1+W 1) D) (value (Z 1+W 1) (Z 1)) = 0 := by
  have p : PolyMat Z := by
    rw [funext z]
    exact (g.1.mul (.const X)).mul (B:=fun s => (H s)ᵀ) (fun i j => h.1 j i)
  apply transport_initial (p.add w) p _ D
  intro V
  have y : V ∈ attainable x := by rw [attainable_top x re]; exact Submodule.mem_top
  obtain ⟨A,B,N,α,β,n,rfl⟩ := y
  let R := fun s => covary (G s) (H s) N
  have q : PolyMat R := covary_poly g.1 h.1 _
  refine ⟨fun s => velocity A B (R s) (Z s) (W s),?_,?_,fun s => ?_⟩
  · exact (((PolyMat.const A).mul p).add (p.mul (.const Bᵀ))).add
      ((q.add ((PolyMat.const (sharp A)ᵀ).mul w)).add (w.mul (.const (sharp B))))
  · simp [velocity,z,R,carry,covary,g.2.1,h.2.1,o]
  · have v : incident (Z s) (R s) := by rw [z]; exact n.move (g.2.2 s) (h.2.2 s)
    have t : (Z s).rank = r := by rw [z,carry_rank (g.2.2 s) (h.2.2 s),rank]
    exact eq _ _ _ (l s) (velocity_along α β (a s) v t)

end SP03.Series
end
