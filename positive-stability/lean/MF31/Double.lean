module

public import MF31.Quaternion

@[expose] public section
namespace MF31.Cube
open Matrix
noncomputable section

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

namespace Pair

def patch (x y u v : ℝ) (U : Mat) (a b c s : ℝ) :=
  let t := min 1 (2*s)
  let w := max 0 (2*s-1)
  fromBlocks (pol (change t x 1) (change t y (sgn y)) a b c)
    ((1-t) • (b • U + c • (rot x y * U + U * rot u v)) + w • twist y v)
    (-(w • twist y v)) (pol (change t u 1) (change t v (sgn v)) a b c)

theorem patch_cont (x y u v : ℝ) (U : Mat) :
    Continuous (fun p : ℝ × ℝ × ℝ × ℝ => patch x y u v U p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  have hr (r q : ℝ) : Continuous (fun s : ℝ =>
      rot (change (min 1 (2*s)) r 1) (change (min 1 (2*s)) q (sgn q))) := by
    apply continuous_matrix
    intro i j
    fin_cases i <;> fin_cases j <;> simp [rot,change] <;> fun_prop
  have he (r q : ℝ) : Continuous (fun p : ℝ × ℝ × ℝ × ℝ =>
      pol (change (min 1 (2*p.2.2.2)) r 1) (change (min 1 (2*p.2.2.2)) q (sgn q))
        p.1 p.2.1 p.2.2.1) := by
    unfold pol
    have hh := (hr r q).comp (show Continuous (fun p : ℝ × ℝ × ℝ × ℝ => p.2.2.2) by fun_prop)
    exact ((continuous_fst.smul continuous_const).add
      (continuous_snd.fst.smul hh)).add (continuous_snd.snd.fst.smul (hh.matrix_mul hh))
  apply continuous_matrix
  intro i j
  rcases i with i|i <;> rcases j with j|j <;>
    simp only [patch,fromBlocks_apply₁₁,fromBlocks_apply₁₂,fromBlocks_apply₂₁,fromBlocks_apply₂₂,
      Matrix.neg_apply,Matrix.smul_apply,Matrix.add_apply,smul_eq_mul]
  · exact (continuous_apply j).comp ((continuous_apply i).comp (he x y))
  · fun_prop
  · fun_prop
  · exact (continuous_apply j).comp ((continuous_apply i).comp (he u v))

theorem patch_ext (x y u v : ℝ) (hx : 0 < x) (hy : y ≠ 0)
    (hu : 0 < u) (hv : v ≠ 0) (U : Mat) :
    Extends (fromBlocks (rot x y) U 0 (rot u v)) := by
  refine ⟨patch x y u v U,patch_cont x y u v U,?_,?_⟩
  · intro a b c
    conv_rhs => rw [← fromBlocks_one (l:=Fin 2) (m:=Fin 2)]
    simp only [fromBlocks_multiply,fromBlocks_add,fromBlocks_smul,smul_zero,zero_add,add_zero,Matrix.zero_mul,Matrix.mul_zero]
    norm_num [patch,change,pol,fromBlocks_multiply,fromBlocks_add,fromBlocks_smul]
  intro a b c s ha hb hc hs hp he
  rcases le_or_gt (2*s) 1 with ht|ht
  · have ht' : 0 < a+b+c := hp.resolve_right (by linarith)
    simp only [patch,min_eq_right ht,max_eq_left (sub_nonpos.mpr ht),zero_smul,add_zero,
      neg_zero,det_fromBlocks_zero₂₁]
    exact (cut_unit _ _ _ _ _ _ hx hy ha hb hc ht' he (by positivity) ht).mul
      (cut_unit _ _ _ _ _ _ hu hv ha hb hc ht' he (by positivity) ht)
  · have eq : patch x y u v U a b c s = four y v a b c (2*s-1) := by
      simp [patch,min_eq_left ht.le,max_eq_right (sub_nonneg.mpr ht.le),change,four]
    rw [eq]
    exact four_unit _ _ _ _ _ _ (by linarith)

end Pair
open Pair

theorem double_extends
    (A : Matrix ι ι ℝ) (x y : ℝ) (hx : 0 < x) (hy : y ≠ 0) (S : Matrix ι (Fin 2 ⊕ κ) ℝ)
    (T : Matrix (Fin 2 ⊕ κ) ι ℝ) (U : Matrix (Fin 2) κ ℝ) (B : Matrix κ κ ℝ)
    (hst : S*T = 1) (hts : T*S = 1) (he : T*A*S = fromBlocks !![-x,-y;y,-x] U 0 B)
    (x' y' : ℝ) (hx' : 0 < x') (hy' : y' ≠ 0) {m : ℕ} (S' : Matrix κ (Fin 2 ⊕ Fin m) ℝ)
    (T' : Matrix (Fin 2 ⊕ Fin m) κ ℝ) (U' : Matrix (Fin 2) (Fin m) ℝ)
    (C : Matrix (Fin m) (Fin m) ℝ) (hst' : S'*T' = 1) (hts' : T'*S' = 1)
    (he' : T'*B*S' = fromBlocks !![-x',-y';y',-x'] U' 0 C) (hc : Extends C) : Extends A := by
  apply Extends.sim _ S T hst hts he
  let R := fromBlocks (1 : Mat) 0 0 S'
  let P := fromBlocks (1 : Mat) 0 0 T'
  have hr : R*P = 1 := by simp [R,P,fromBlocks_multiply,hst']
  have hp : P*R = 1 := by simp [R,P,fromBlocks_multiply,hts']
  refine Extends.sim (B:=fromBlocks (rot x y) (U*S') 0
    (fromBlocks (rot x' y') U' 0 C)) ?_ R P hr hp ?_
  · let V := U*S'
    let K := V.submatrix id Sum.inl
    let N : Matrix (Fin 2 ⊕ Fin 2) (Fin m) ℝ := Matrix.of (fun i j =>
      Sum.elim (fun a => V a (Sum.inr j)) (fun b => U' b j) i)
    have h := ((patch_ext x y x' y' hx hy hx' hy' K).blocks hc N).relabel
      (Equiv.sumAssoc (Fin 2) (Fin 2) (Fin m)).symm
    convert h using 1
    ext i j
    rcases i with i|i|i <;> rcases j with j|j|j <;> rfl
  · simp [P,R,fromBlocks_multiply,he',rot]

end
end MF31.Cube
