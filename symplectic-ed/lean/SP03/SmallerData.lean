module
public import SP03.FixedFrames

/-! Arbitrary infinitesimal variation of the smaller matrix. -/
@[expose] public section
noncomputable section
namespace SP03.Series
open Matrix
variable {m n k : ℕ} {U Z P Q H V : ComplexMat m} {G E : Rect m n ℂ}

def enlarge (G E : Rect m n ℂ) (Y : ComplexMat n) := G*Y*dag E
def smaller (G E : Rect m n ℂ) (V : ComplexMat m) := dag G*V*E

theorem Embeds.apply (u : Embeds P E) : P*E=E := by
  rw [← u.large,Matrix.mul_assoc,u.small,Matrix.mul_one]
theorem Embeds.fix (u : Embeds P E) : dag E*P=dag E := by
  rw [← u.large,← Matrix.mul_assoc,u.small,Matrix.one_mul]

theorem shrink_expand (g : Embeds Q G) (h : Embeds P E) (Y : ComplexMat n) :
    smaller G E (enlarge G E Y) = Y := by
  rw [smaller,enlarge,← Matrix.mul_assoc,← Matrix.mul_assoc,g.small,Matrix.one_mul,
    Matrix.mul_assoc,h.small,Matrix.mul_one]
theorem expand_shrink (g : Embeds Q G) (h : Embeds P E) (V : ComplexMat m) :
    enlarge G E (smaller G E V) = compress P Q V := by
  rw [enlarge,smaller,← Matrix.mul_assoc,← Matrix.mul_assoc,g.large,Matrix.mul_assoc,h.large]
  rfl

theorem normal_enlarge (p : Cut H P) (q : Cut (sharp H) Q)
    (g : Embeds Q G) (h : Embeds P E) (Y : ComplexMat n) :
    Normal H (enlarge G E Y) := by
  have a : sharp H*G=0 := by rw [← g.apply,← Matrix.mul_assoc,q.zero,Matrix.zero_mul]
  have b : dag E*sharp H=0 := by rw [← h.fix,Matrix.mul_assoc,p.reverse,Matrix.mul_zero]
  have l : sharp H*enlarge G E Y=0 := by
    rw [enlarge,← Matrix.mul_assoc,← Matrix.mul_assoc,a,Matrix.zero_mul,Matrix.zero_mul]
  have r : enlarge G E Y*sharp H=0 := by rw [enlarge,Matrix.mul_assoc,b,Matrix.mul_zero]
  exact ⟨l.trans (by simpa using (congrArg sharp l).symm),
    r.trans (by simpa using (congrArg sharp r).symm)⟩

theorem rect_derivative (d : Derivation ℚ ℂ ℂ) (A : Rect m n ℂ) (B : Rect n k ℂ) :
    (A*B).map d = A.map d*B+A*B.map d := by
  ext i j
  simp only [Matrix.map_apply,Matrix.mul_apply,map_sum,Derivation.leibniz,
    Matrix.add_apply,smul_eq_mul,Finset.sum_add_distrib]
  simp only [add_comm,_root_.mul_comm]

theorem smaller_independent (a : AlgebraicIndependent ℚ (flat U)) (c : central U Z)
    (p : Cut (flipJ Z) P) (q : Cut (sharp (flipJ Z)) Q)
    {B A : Rect m n (fixed U Z)}
    (g : Embeds Q (B.map (fixed U Z).subtype)) (h : Embeds P (A.map (fixed U Z).subtype)) :
    AlgebraicIndependent ℚ (flat (smaller (B.map (fixed U Z).subtype)
      (A.map (fixed U Z).subtype) (U-Z))) := by
  let f := (fixed U Z).subtype
  let G := B.map f
  let E := A.map f
  apply free_independent
  intro w
  let Y := matrixOf w
  obtain ⟨d,b⟩ := independent_free a (flat (enlarge G E Y))
  have dd : md d U=enlarge G E Y := Matrix.ext fun i j => b (i,j)
  have l : Normal (flipJ Z) (md d U) := by rw [dd]; exact normal_enlarge p q g h Y
  have zu : (U-Z).map d=enlarge G E Y := by
    change md d (U-Z)=_
    rw [md_sub0,dd,central_constant a c d l,sub_zero]
  have ge : (dag G).map d=0 := by
    rw [show dag G=(dag B).map f from (map_dag f B).symm]
    exact Matrix.ext fun i j => (dag B i j).property d l
  have ee : E.map d=0 := Matrix.ext fun i j => (A i j).property d l
  have x : (smaller G E (U-Z)).map d=Y := by
    rw [smaller,rect_derivative,rect_derivative,ge,ee,zu,Matrix.zero_mul,Matrix.mul_zero,
      zero_add,add_zero]
    exact shrink_expand g h Y
  exact ⟨d,fun i => congrArg (fun M => M i.1 i.2) x⟩

end SP03.Series
end
