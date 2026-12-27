module
public import Transfer.Eliminate
public import Mathlib.Topology.Instances.Sign
public import TauCeti.Topology.Algebra.MvPolynomial.Nonvanishing
public import Mathlib.Topology.Algebra.MvPolynomial

/-! Test whether a rejection has interior.  If a nonconstant branch
test vanishes on the boundary, the decision at that point alone is
insufficient to reject density. Identically zero tests have to be retained. -/
@[expose] public section
namespace MF25.QE
open Filter Topology
variable {σ : Type} {n : ℕ}

namespace E
def splitFirst (p : E (Fin (n+1))) : U (Fin n) :=
  (p.reindex (Fin.cases none some)).uni

theorem splitFirst_eval (v : Fin n → ℝ) (x : ℝ) (p : E (Fin (n+1))) :
    (U.eval v p.splitFirst).eval x = eval (Fin.cons x v : Fin (n+1) → ℝ) p := by
  rw [splitFirst,eval_uni,eval_reindex]
  congr 1
  funext i
  cases i using Fin.cases <;> simp [push]

/-- Identity testing by recursive coefficient extraction. -/
def ident : (n : ℕ) → E (Fin n) → Bool
  | 0, p => decide (p.integer Fin.elim0 = 0)
  | k+1, p =>
    let q := p.splitFirst
    decide (∀ i : Fin (q.bound + 1), ident k (q.coeff i).fold = true)

theorem ident_iff (p : E (Fin n)) :
    ident n p = true ↔ ∀ v, eval v p = 0 := by
  induction n with
  | zero =>
    rw [ident,decide_eq_true_eq]
    have h (v : Fin 0 → ℝ) : eval v p = ↑(p.integer Fin.elim0) := by
      rw [cast_integer]
      exact congrArg (fun w => eval w p) (Subsingleton.elim _ _)
    simp_rw [h,Int.cast_eq_zero]
    simp
  | succ n ih =>
    simp only [ident,decide_eq_true_eq,ih,eval_fold,U.eval_coeff]
    have h (v : Fin n → ℝ) : U.eval v p.splitFirst = 0 ↔
        ∀ x, eval (Fin.cons x v : Fin (n+1) → ℝ) p = 0 := by
      constructor
      · intro z x
        rw [← splitFirst_eval,z,Polynomial.eval_zero]
      · intro hv
        apply Polynomial.funext
        intro x
        rw [splitFirst_eval,hv,Polynomial.eval_zero]
    constructor
    · intro hz w
      have z : U.eval (Fin.tail w) p.splitFirst = 0 := by
        ext i
        rw [Polynomial.coeff_zero]
        by_cases hi : i < p.splitFirst.bound+1
        · exact hz ⟨i,hi⟩ _
        exact Polynomial.coeff_eq_zero_of_natDegree_lt
          ((U.le_bound _ _).trans_lt (by omega))
      simpa using (h _).mp z (w 0)
    · intro hz i v
      rw [(h v).mpr (fun _ => hz _),Polynomial.coeff_zero]

noncomputable def mv : E σ → MvPolynomial σ ℝ
  | .var i => .X i
  | .int a => .C (a:ℝ)
  | .add a b => a.mv + b.mv
  | .neg a => -a.mv
  | .mul a b => a.mv * b.mv

theorem eval_mv (v : σ → ℝ) (p : E σ) :
    MvPolynomial.eval v p.mv = eval v p := by induction p <;> simp_all [mv]

theorem cont (p : E σ) : Continuous (fun v => eval v p) := by
  simp_rw [← eval_mv]
  exact p.mv.continuous_eval

theorem dense_ne (p : E (Fin n)) (h : ident n p ≠ true) :
    Dense {v | eval v p ≠ 0} := by
  have hn : p.mv ≠ 0 := by
    intro hz
    apply h
    exact (ident_iff p).mpr (fun v => by rw [← eval_mv,hz,map_zero])
  simp_rw [← eval_mv]
  exact p.mv.dense_setOf_eval_ne_zero hn
end E

namespace Tree

/-- Delete boundary decisions and retain open rejections. -/
def hole : Tree (Fin n) Bool → Tree (Fin n) Bool
  | .leaf b => .leaf (!b)
  | .branch p k =>
    if E.ident n p then hole (k 0)
    else .branch p fun s => if s = 0 then .leaf false else hole (k s)

theorem hole_open (t : Tree (Fin n) Bool) (v : Fin n → ℝ) (h : eval v t.hole = true) :
    ∀ᶠ w in 𝓝 v, eval w t ≠ true := by
  induction t with
  | leaf b => simp [hole] at h; simp [h]
  | branch p k ih =>
    rw [hole] at h
    split at h
    · rename_i z
      filter_upwards [ih 0 h] with w hw
      rw [eval,(E.ident_iff p).mp z w,sign_zero]
      exact hw
    · rw [eval] at h
      split at h
      · simp at h
      rename_i ne
      have same : ∀ᶠ w in 𝓝 v, SignType.sign (p.eval w) = SignType.sign (p.eval v) :=
        ((continuousAt_sign_of_ne_zero (sign_ne_zero.mp ne)).comp
          (f := fun w => p.eval w) p.cont.continuousAt).preimage_mem_nhds
            ((isOpen_discrete _).mem_nhds (Set.mem_singleton _))
      filter_upwards [same,ih _ h] with w hw hn
      rw [eval,hw]
      exact hn

theorem find_hole (t : Tree (Fin n) Bool) (s : Set (Fin n → ℝ)) (op : IsOpen s)
    (ne : s.Nonempty) (miss : ∀ v ∈ s, eval v t ≠ true) :
    ∃ v ∈ s, eval v t.hole = true := by
  induction t generalizing s with
  | leaf b =>
    obtain ⟨v,hv⟩ := ne
    refine ⟨v,hv,?_⟩
    simpa [hole] using miss v hv
  | branch p k ih =>
    rw [hole]
    split
    · rename_i z
      exact ih 0 s op ne (fun v hv => by
        simpa only [eval,(E.ident_iff p).mp z v,sign_zero] using miss v hv)
    · rename_i nz
      obtain ⟨v,z,hv⟩ := (p.dense_ne nz).exists_mem_open op ne
      let a := SignType.sign (p.eval v)
      have ha : a ≠ 0 := sign_ne_zero.mpr z
      have nb : {w | SignType.sign (p.eval w) = a} ∈ 𝓝 v :=
        ((continuousAt_sign_of_ne_zero z).comp
          (f := fun w => p.eval w) p.cont.continuousAt).preimage_mem_nhds
            ((isOpen_discrete _).mem_nhds (Set.mem_singleton _))
      obtain ⟨u,hu,ou,vu⟩ := mem_nhds_iff.mp nb
      obtain ⟨w,⟨hw,wu⟩,out⟩ := ih a (s ∩ u) (op.inter ou) ⟨v,hv,vu⟩
        (fun y hy => by
          have hy' : SignType.sign (p.eval y) = a := hu hy.2
          simpa only [eval,hy'] using miss y hy.1)
      have hw' : SignType.sign (p.eval w) = a := hu wu
      exact ⟨w,hw,by rw [eval,hw',ite_eq_right ha]; exact out⟩

theorem dense_iff (t : Tree (Fin n) Bool) :
    Dense {v | eval v t = true} ↔ ¬∃ v, eval v t.hole = true := by
  constructor
  · rintro hd ⟨v,hv⟩
    obtain ⟨w,hw,h⟩ := hd.inter_nhds_nonempty (t.hole_open v hv)
    exact h hw
  · intro no
    apply dense_iff_inter_open.mpr
    intro s op ne
    by_contra dis
    obtain ⟨v,_,hv⟩ := t.find_hole s op ne (fun w hw h => dis ⟨w,hw,h⟩)
    exact no ⟨v,hv⟩

end Tree
end MF25.QE
