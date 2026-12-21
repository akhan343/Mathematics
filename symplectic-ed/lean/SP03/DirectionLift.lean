module
public import SP03.NormalSpecialization

/-! A polynomial identity persists if each initial direction admits a
polynomial lift. The lifts need not depend algebraically on the direction. -/
@[expose] public section
noncomputable section
namespace SP03.Series
open Polynomial
variable {m d : ℕ}

abbrev LiftPoly (m : ℕ) := Polynomial (MvPolynomial (Entry m) ℂ)

def testLift (L : LiftPoly m) (s : ℂ) (V : ComplexMat m) :=
  L.eval₂ (MvPolynomial.eval (flat V)) s

theorem testLift_path {P : ℂ → ComplexMat m} (p : PolyMat P) (L : LiftPoly m) :
    PolyFn fun s => testLift L s (P s) := by
  apply poly_eval₂_path (φ:=fun s => MvPolynomial.eval (flat (P s)))
  intro x
  induction x using MvPolynomial.induction_on with
  | C c => simp only [MvPolynomial.eval_C]; exact .const _
  | add f g a b => simp only [map_add]; exact a.add b
  | mul_X f i a => simp only [map_mul,MvPolynomial.eval_X]; exact a.mul (p i.1 i.2)

theorem lift_identity (L : LiftPoly m)
    (h : ∀ V : ComplexMat m, ∃ P : ℂ → ComplexMat m,
      PolyMat P ∧ P 0 = V ∧ ∀ s, testLift L s (P s) = 0) : L = 0 := by
  by_contra ne
  induction l : L.natDegree using Nat.strong_induction_on generalizing L with
  | ind l ih =>
    have a : L.coeff 0 = 0 := by
      apply MvPolynomial.funext
      intro x
      obtain ⟨P,_,p,e⟩ := h (matrixOf x)
      have k := e 0
      rwa [testLift,eval₂_at_zero,p,flat_matrix,← map_zero (MvPolynomial.eval x)] at k
    obtain ⟨B,e⟩ := X_dvd_iff.mpr a
    have n : B ≠ 0 := fun z => ne (by rw [e,z,mul_zero])
    rw [e,natDegree_X_mul n] at l
    refine ih B.natDegree (by omega) B ?_ n rfl
    intro V
    obtain ⟨P,p,g,b⟩ := h V
    refine ⟨P,p,g,?_⟩
    have t (s : ℂ) (ns : s ≠ 0) : testLift B s (P s) = 0 := by
      have k := b s
      rw [testLift,e,eval₂_mul,eval₂_X] at k
      exact (mul_eq_zero.mp k).resolve_left ns
    intro s
    exact (eq_or_ne s 0).elim (fun z => by rw [z]; exact (testLift_path p B).fill t) (t s)

theorem overlay_lift (k : Mask m) {U : ℂ → ComplexMat m} (u : PolyMat U) (a : DataPoly m) :
    ∃ L : LiftPoly m, ∀ s V, testLift L s V =
      MvPolynomial.aeval (flat (overlay k (U s) V)) a := by
  induction a using MvPolynomial.induction_on with
  | C c => exact ⟨C (MvPolynomial.C (c:ℂ)),fun s V => by simp [testLift]⟩
  | add p q hp hq =>
    obtain ⟨A,e⟩ := hp
    obtain ⟨B,f⟩ := hq
    refine ⟨A+B,fun s V => ?_⟩
    rw [map_add,← e,← f]
    exact eval₂_add _ _
  | mul_X p i hp =>
    obtain ⟨A,e⟩ := hp
    obtain ⟨b,f⟩ := u i.1 i.2
    let B : LiftPoly m := if k i then b.map MvPolynomial.C else C (MvPolynomial.X i)
    refine ⟨A*B,fun s V => ?_⟩
    rw [map_mul,← e,MvPolynomial.aeval_X,testLift,eval₂_mul,testLift]
    congr 1
    change _ = if k i then U s i.1 i.2 else flat V i
    unfold B
    split
    · rw [eval₂_eq_eval_map,map_map,show (MvPolynomial.eval (flat V)).comp MvPolynomial.C = RingHom.id ℂ from
        RingHom.ext fun _ => MvPolynomial.eval_C _,map_id,f]
    · rw [eval₂_C,MvPolynomial.eval_X]

theorem table_lift (k : Mask m) {U Z : ℂ → ComplexMat m} (u : PolyMat U)
    (z : PolyMat Z) (a : Table m d) :
    ∃ L : LiftPoly m, ∀ s V, testLift L s V =
      readTable a (overlay k (U s) V) (value (U s) (Z s)) := by
  choose A e using fun i => overlay_lift k u (a i)
  obtain ⟨p,g⟩ := u.objective z
  refine ⟨∑ i, A i * (p.map MvPolynomial.C)^i.val, fun s V => ?_⟩
  rw [testLift,eval₂_finsetSum,readTable]
  apply Finset.sum_congr rfl
  intro i _
  rw [eval₂_mul,eval₂_pow,← e,testLift,eval₂_eq_eval_map,eval₂_eq_eval_map,
      map_map,show (MvPolynomial.eval (flat V)).comp MvPolynomial.C = RingHom.id ℂ from
        RingHom.ext fun _ => MvPolynomial.eval_C _,map_id,g]

theorem transport_initial {k : Mask m} {U Z : ℂ → ComplexMat m} (u : PolyMat U)
    (z : PolyMat Z) {a : Table m d}
    (h : ∀ V : ComplexMat m, ∃ P : ℂ → ComplexMat m, PolyMat P ∧ P 0 = V ∧
      ∀ s, readTable a (overlay k (U s) (P s)) (value (U s) (Z s)) = 0)
    (V : ComplexMat m) : readTable a (overlay k (U 1) V) (value (U 1) (Z 1)) = 0 := by
  obtain ⟨L,e⟩ := table_lift k u z a
  have b : L = 0 := by
    apply lift_identity
    intro W
    obtain ⟨P,p,q,w⟩ := h W
    exact ⟨P,p,q,fun s => (e _ _).trans (w s)⟩
  rw [← e,b,testLift,eval₂_zero]

end SP03.Series
end
