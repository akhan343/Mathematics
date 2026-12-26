module
public import SP03.SymAdaptGram
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Algebra.Ring.Parity

/-! Move a factor through a trace by using opposite anticommutation laws
on a subspace and on its quotient. No invariant complement is needed. -/
@[expose] public section
noncomputable section
namespace SP03.SymmetricCut.Place.Adapt
open Matrix
set_option maxHeartbeats 800000
variable {K i : Type} [Field K] [Fintype i] [DecidableEq i]
  {A T U W B X Y G : Matrix i i K}

theorem inner (M : Matrix i i K) : ∃ C, M*C*M = M := by
  let f := M.mulVecLin
  obtain ⟨p,hp⟩ := f.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (by rintro ⟨y,x,rfl⟩; exact ⟨x,rfl⟩))
  obtain ⟨q,hq⟩ := f.range.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  refine ⟨Matrix.toLin'.symm (p.comp q),Matrix.toLin'.injective ?_⟩
  rw [toLin'_mul,toLin'_mul,LinearEquiv.apply_symm_apply]
  change (f ∘ₗ (p ∘ₗ q)) ∘ₗ f = f
  apply LinearMap.ext
  intro x
  have k : q (f x) = f.rangeRestrict x := DFunLike.congr_fun hq (f.rangeRestrict x)
  have t : f (p (f.rangeRestrict x)) = f x := congrArg Subtype.val
    (DFunLike.congr_fun hp (f.rangeRestrict x))
  simp only [LinearMap.comp_apply,k,t]

def Stable (A X : Matrix i i K) : Prop := ∃ Y, A * X = Y * A
def Kills (A X : Matrix i i K) : Prop := ∃ Y, X = Y * A

omit [DecidableEq i] in
theorem Stable.mul (h : Stable A X) (k : Stable A Y) : Stable A (X*Y) := by
  obtain ⟨V,v⟩ := h
  obtain ⟨S,s⟩ := k
  exact ⟨V*S,by rw [← Matrix.mul_assoc,v,Matrix.mul_assoc,s,Matrix.mul_assoc]⟩

theorem Stable.pow (h : Stable A X) (n : ℕ) : Stable A (X^n) := by
  induction n with
  | zero => exact ⟨1,by rw [pow_zero,Matrix.mul_one,Matrix.one_mul]⟩
  | succ n ih => rw [pow_succ]; exact ih.mul h

omit [DecidableEq i] in
theorem Kills.right (h : Kills A X) (k : Stable A Y) : Kills A (X*Y) := by
  obtain ⟨V,v⟩ := h
  obtain ⟨S,s⟩ := k
  exact ⟨V*S,by rw [v,Matrix.mul_assoc,s,Matrix.mul_assoc]⟩

omit [DecidableEq i] in
theorem Kills.left (h : Kills A X) (Y) : Kills A (Y*X) := by
  obtain ⟨V,v⟩ := h
  exact ⟨Y*V,by rw [v,Matrix.mul_assoc]⟩

omit [DecidableEq i] in
theorem Kills.sum (h : Kills A X) (k : Kills A Y) : Kills A (X+Y) := by
  obtain ⟨V,v⟩ := h
  obtain ⟨S,s⟩ := k
  exact ⟨V+S,by rw [v,s,Matrix.add_mul]⟩

theorem Kills.trace (h : Kills A X) (ax : A*X = 0) : X.trace = 0 := by
  obtain ⟨G,g⟩ := inner A
  obtain ⟨V,v⟩ := h
  have e : X * G * A = X := by rw [v,Matrix.mul_assoc V,Matrix.mul_assoc V,
    g]
  have f := trace_mul_comm (X * G) A
  rwa [e,← Matrix.mul_assoc A,ax,Matrix.zero_mul,trace_zero] at f

theorem swivel (s : Stable A T) (w : Stable A W) (x : Stable A X)
    (m : Kills A (T*X+X*T)) (z : A*(T*W+W*T) = 0) :
    (W*T*X).trace = -(W*X*T).trace := by
  obtain ⟨G,g⟩ := inner A
  let D := G * (A*W)
  have ad : A*D = A*W := by
    unfold D
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,g]
  have dk : Kills A D := by
    obtain ⟨S,e⟩ := w
    exact ⟨G*S,by unfold D; rw [e,Matrix.mul_assoc]⟩
  have z' : A*(T*D+D*T)=0 := by
    obtain ⟨S,e⟩ := s
    rw [Matrix.mul_add,← Matrix.mul_assoc,e,Matrix.mul_assoc,ad,← Matrix.mul_assoc A D,ad]
    rwa [Matrix.mul_add,← Matrix.mul_assoc,e,Matrix.mul_assoc,← Matrix.mul_assoc A W] at z
  have h := (((dk.left T).sum (dk.right s)).right x).trace
    (by rw [← Matrix.mul_assoc,z',Matrix.zero_mul])
  have eq : (W*(T*X+X*T)).trace = (D*(T*X+X*T)).trace := by
    obtain ⟨Y,y⟩ := m
    rw [y,← Matrix.mul_assoc,← Matrix.mul_assoc,trace_mul_comm _ A,
      trace_mul_comm (D*Y) A,← Matrix.mul_assoc,← Matrix.mul_assoc,ad]
  rw [Matrix.add_mul,trace_add,Matrix.mul_assoc T,trace_mul_comm T] at h
  rw [Matrix.mul_add,Matrix.mul_add,← Matrix.mul_assoc,← Matrix.mul_assoc,
    ← Matrix.mul_assoc,← Matrix.mul_assoc] at eq
  rw [trace_add,trace_add] at eq
  exact eq_neg_iff_add_eq_zero.mpr (eq.trans ((add_comm _ _).trans h))

theorem trace_shift (s : Stable A T) (w : Stable A W) (x : Stable A U)
    (m : Kills A (T*U+U*T)) (z : A*(T*W+W*T) = 0) (d : ℕ) :
    ∀ j : ℕ, (W*T^d*U*T^j).trace = (-1:K)^d * (W*U*T^(d+j)).trace := by
  induction d with
  | zero => intro j; simp
  | succ d ih =>
    intro j
    have h : Kills A (T*(T^d*U*T^j)+(T^d*U*T^j)*T) := by
      have e := (m.left (T^d)).right (s.pow j)
      rw [Matrix.mul_add,Matrix.add_mul] at e
      rw [Matrix.mul_assoc (T^d*U) (T^j), ← pow_succ, pow_succ' T j,
        ← Matrix.mul_assoc T, ← Matrix.mul_assoc T, ← pow_succ', pow_succ T d]
      simpa only [Matrix.mul_assoc] using e
    have g := swivel s w (((s.pow d).mul x).mul (s.pow j)) h z
    rw [pow_succ' T d, pow_succ (-1:K),mul_neg_one,neg_mul, Nat.succ_add,
      ← Nat.add_succ, ← ih (j+1),pow_succ]
    simpa only [Matrix.mul_assoc] using g

end SP03.SymmetricCut.Place.Adapt
end
