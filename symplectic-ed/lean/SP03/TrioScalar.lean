module
public import SP03.TrioSpectrum

/-! The repeated-eigenvalue case forces a scalar Gram product. This excludes a nontrivial Jordan block. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge.Plane
open Matrix


namespace Trio
open Slice.Four
variable {a b u v s t x y z w : ℂ} {p q : V ℂ}
variable {o : Fin 3 → Bool} {A B : Triple ℂ} {α β γ : ℂ}
variable {d : Idx 3 → ℂ} {r : Idx 3 → V ℂ}

variable {X Y : ComplexMat 3} {P Q E H : Frame 3 ℂ} {K L : Sq 2 ℂ}
variable {l : Fin 2 → ℂ}


set_option maxHeartbeats 800000 in
theorem scalar (a : AlgebraicIndependent ℚ d) (k : Kᵀ=K) (l : Lᵀ=L)
    (tr : u+u=(K*L).trace) (det : u*u=(K*L).det)
    (p : P*K+std 3 ℂ*P*(s • cross)=diagonal d*Q)
    (r : Q*L+std 3 ℂ*Q*(t • cross)=diagonal d*P)
    (inv : Eᵀ*P=1) : K*L=u • (1 : Sq 2 ℂ) := by
  have y : P*(K*L)=u • P := by
    ext i j
    by_cases occ : P i 0≠0 ∨ P i 1≠0
    swap
    · push Not at occ
      fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two,occ]
    have z := row_condition a i k l tr det p r occ
    have g' : evalCell (d i) (d i.swap) u u (s*t) ((K.det-s^2)*(L.det-t^2))=0 := by
      rcases z with b|b
      · exact b
      · simp only [pairRow,Sum.swap_swap,evalCell] at b
        unfold evalCell
        linear_combination b
    have nd : d i^2-d i.swap^2≠0 := by
      simp only [pow_two]
      exact sub_ne_zero.mpr fun z => Pole.other_ne i ((distinct_data a).2.1 z)
    rw [Slice.Four.stdJ] at p r
    have q := congrArg (fun M : Frame 3 ℂ => Slice.Four.J 3 ℂ*M) p
    have z := congrArg (fun M : Frame 3 ℂ => Slice.Four.J 3 ℂ*M) r
    rw [Matrix.mul_add,← Matrix.mul_assoc,← Matrix.mul_assoc (Slice.Four.J 3 ℂ) (Slice.Four.J 3 ℂ*P),
      Slice.Four.J_mul,Matrix.neg_mul,Slice.Four.Jdiag] at q
    rw [Matrix.mul_add,← Matrix.mul_assoc,← Matrix.mul_assoc (Slice.Four.J 3 ℂ) (Slice.Four.J 3 ℂ*Q),
      Slice.Four.J_mul,Matrix.neg_mul,Slice.Four.Jdiag] at z
    have km : K 1 0=K 0 1 := congrArg (fun M => M 0 1) k
    have lm : L 1 0=L 0 1 := congrArg (fun M => M 0 1) l
    have w {M N : Frame 3 ℂ} (h : M=N) := And.intro
      (show M i 0=N i 0 from congrArg (fun D => D i 0) h)
      (show M i 1=N i 1 from congrArg (fun D => D i 1) h)
    have g := And.intro (w p) (And.intro (w q) (And.intro (w r) (w z)))
    simp only [Matrix.diagonal_mul,Function.comp_apply] at g
    have pr (M : Frame 3 ℂ) (N : Sq 2 ℂ) (i j) : (M*N) i j=M i 0*N 0 j+M i 1*N 1 j := by
      rw [Matrix.mul_apply,Fin.sum_univ_two]
    simp [pr,km,lm,cross] at g
    obtain ⟨⟨p₀,p₁⟩,⟨q₀,q₁⟩,⟨r₀,r₁⟩,s₀,s₁⟩ := g
    have b := (distinct_data a).1
    have e := eliminate (b i) (b i.swap) (u:=K 0 0) (v:=K 1 1) (h:=K 0 1)
      (s:=s) (e:=L 0 0) (f:=L 1 1) (g:=L 0 1) (t:=t) (x:=P i 0) (X:=P i 1)
      (y:=(Slice.Four.J 3 ℂ*P) i 0) (Y:=(Slice.Four.J 3 ℂ*P) i 1) (z:=Q i 0) (Z:=Q i 1)
      (w:=(Slice.Four.J 3 ℂ*Q) i 0) (W:=(Slice.Four.J 3 ℂ*Q) i 1)
      (by linear_combination p₀) (by linear_combination p₁)
      (by linear_combination q₀) (by linear_combination q₁)
      (by linear_combination r₀) (by linear_combination r₁)
      (by linear_combination s₀) (by linear_combination s₁)

    simp only [det_fin_two,Matrix.trace,diag_apply,Matrix.mul_apply,Fin.sum_univ_two,km,lm,
      evalCell] at tr g'
    apply mul_left_cancel₀ nd
    rcases (show j=0 ∨ j=1 by omega) with rfl|rfl <;> simp only [Matrix.mul_apply,Fin.sum_univ_two,Matrix.smul_apply,smul_eq_mul,km,lm]
    · linear_combination e.1-P i 0*g'-P i 0*d i^2*tr
    · linear_combination e.2-P i 1*g'-P i 1*d i^2*tr
  have e := congrArg (fun M => Eᵀ*M) y
  rwa [← Matrix.mul_assoc,inv,Matrix.one_mul,Matrix.mul_smul,inv] at e

end Trio

end SP03.Series.Gauge.Plane
end

