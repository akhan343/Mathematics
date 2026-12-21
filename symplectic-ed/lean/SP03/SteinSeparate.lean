module
public import SP03.SteinMotion

/-! A prescribed diagonal entry is injective on every independent Stein fibre. -/
@[expose] public section
noncomputable section
namespace SP03.Stein
open Matrix
variable {m : ℕ}

variable {b c d Y Z : Sq m}

def Motion (δ : Derivation ℚ ℂ ℂ) (M b c d : Sq m) :=
  Moves δ b M (dual M) ∧ Moves δ c (dual M) M ∧ Moves δ d (dual M) (dual M)

theorem motion_exists (a : Independent b c d) (M : Sq m) :
    ∃ δ, Motion δ M b c d := by
  obtain ⟨A,_,v⟩ := auxiliary a
  obtain ⟨δ,_,p,q,r⟩ := v 0 (M*b-b*dual M) (dual M*c-c*M) (dual M*d-d*dual M)
  exact ⟨δ,p,q,r⟩

theorem motion_same {δ ε : Derivation ℚ ℂ ℂ} {M : Sq m}
    (h : Motion δ M b c d) (k : Motion ε M b c d) :
    directions (entries b c d) δ=directions (entries b c d) ε := by
  have t {B J L : Sq m} (u : Moves δ B J L) (v : Moves ε B J L) : B.map δ=B.map ε :=
    Eq.trans u (Eq.symm v)
  funext i
  rcases i with ⟨i,j⟩|⟨i,j⟩|⟨i,j⟩
  · exact congrArg (fun A => A i j) (t h.1 k.1)
  · exact congrArg (fun A => A i j) (t h.2.1 k.2.1)
  · exact congrArg (fun A => A i j) (t h.2.2 k.2.2)

theorem moves_root (a : Independent b c d) (o : Omega Y) (w : psi b c Y=d)
    {δ : Derivation ℚ ℂ ℂ} {M : Sq m} (r : Motion δ M b c d) : Moves δ Y M M := by
  obtain ⟨A,_,v⟩ := auxiliary (graph_independent a o w)
  obtain ⟨ε,_,p,q,s⟩ := v 0 (M*b-b*dual M) (dual M*c-c*M) (M*Y-Y*M)
  have u : Motion ε M b c d := ⟨p,q,w ▸ Moves.propagate (M:=M) s p q o⟩
  have k := swap_equal a (graph_constant o w) (motion_same r u)
  have h : Y.map δ=Y.map ε := Matrix.ext fun i j => congrFun k (.inr (.inr (i,j)))
  exact h.trans s

theorem matrix_separation (h : ∀ M, ∃ δ, Moves δ Y M M) (i : Fin m) (e : Y i i=0) :
    Y=0 := by
  have t (M : Sq m) (j : Fin m) (z : Y j i=0) : (M*Y) j i=(Y*M) j i := by
    obtain ⟨δ,g⟩ := h M
    have l : δ (Y j i)=(M*Y) j i - (Y*M) j i := congrArg (fun B => B j i) (show Y.map δ=_ from g)
    rw [z,map_zero,eq_comm,sub_eq_zero] at l
    exact l
  have col (j : Fin m) : Y j i=0 := by
    by_cases u : i=j
    · rwa [← u]
    have k := t (single i j 1) i e
    simpa [mul_apply,single_apply,u,Ne.symm u] using k
  ext j l
  have k := t (single l i 1) j (col j)
  have z : ((Matrix.single l i 1 : Sq m) * Y) j i=0 := by
    rw [Matrix.mul_apply]
    simp only [col,mul_zero,Finset.sum_const_zero]
  rw [z,mul_single_apply_same,mul_one] at k
  exact k.symm

theorem separate (a : Independent b c d) (i : Fin m) (p : Omega Y ∧ psi b c Y=d)
    (q : Omega Z ∧ psi b c Z=d) (e : Y i i=Z i i) : Y=Z := by
  apply sub_eq_zero.mp
  apply matrix_separation _ i (sub_eq_zero.mpr e)
  intro M
  obtain ⟨δ,k⟩ := motion_exists a M
  exact ⟨δ,(moves_root a p.1 p.2 k).sub (moves_root a q.1 q.2 k)⟩

theorem diagonal_injective (a : Independent b c d) (i : Fin m) :
    Function.Injective (fun C : Fiber b c d => C.val i i) :=
  fun X Y e => Subtype.ext (separate a i X.property Y.property e)

end SP03.Stein
