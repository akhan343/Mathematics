module
public import SP03.PlaneEliminate

/-! Each occupied coordinate pair forces one of two linear conditions in four invariant parameters. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge.Plane
open Matrix


open Filter Topology
variable {m : ℕ} {U X Y : ComplexMat m} {A B E F : Frame m ℂ} {x : State m ℂ}


variable {d : Idx m → ℂ} {K L : Sq 2 ℂ} {s t u v : ℂ}

theorem roots_exist (H : Sq 2 ℂ) : ∃ u v, u+v=H.trace ∧ u*v=H.det := by
  obtain ⟨w,h⟩ := IsAlgClosed.exists_pow_nat_eq (H.trace^2-4*H.det) (n:=2) (by decide)
  refine ⟨(H.trace+w)/2,(H.trace-w)/2,by ring,?_⟩
  linear_combination -h/4

def pairRow (d : Idx m → ℂ) (u v s l : ℂ) (i : Idx m) :=
  evalCell (d i) (d i.swap) u v s l=0

set_option maxHeartbeats 800000 in
theorem row_condition (a : AlgebraicIndependent ℚ d) (i : Idx m)
    (k : Kᵀ=K) (l : Lᵀ=L) (tr : u+v=(K*L).trace) (det : u*v=(K*L).det)
    (p : A*K+std m ℂ*A*(s • cross)=diagonal d*B)
    (r : B*L+std m ℂ*B*(t • cross)=diagonal d*A)
    (occ : A i 0≠0 ∨ A i 1≠0) :
    let w := (K.det-s^2)*(L.det-t^2)
    pairRow d u v (s*t) w i ∨ pairRow d u v (s*t) w i.swap := by
  rw [Slice.Four.stdJ] at p r
  have q := congrArg (fun M : Frame m ℂ => Slice.Four.J m ℂ*M) p
  have z := congrArg (fun M : Frame m ℂ => Slice.Four.J m ℂ*M) r
  rw [Matrix.mul_add,← Matrix.mul_assoc,← Matrix.mul_assoc (Slice.Four.J m ℂ) (Slice.Four.J m ℂ*A),
    Slice.Four.J_mul,Matrix.neg_mul,Slice.Four.Jdiag] at q
  rw [Matrix.mul_add,← Matrix.mul_assoc,← Matrix.mul_assoc (Slice.Four.J m ℂ) (Slice.Four.J m ℂ*B),
    Slice.Four.J_mul,Matrix.neg_mul,Slice.Four.Jdiag] at z
  have km : K 1 0=K 0 1 := congrArg (fun M => M 0 1) k
  have lm : L 1 0=L 0 1 := congrArg (fun M => M 0 1) l
  have w {M N : Frame m ℂ} (h : M=N) := And.intro
    (show M i 0=N i 0 from congrArg (fun D => D i 0) h)
    (show M i 1=N i 1 from congrArg (fun D => D i 1) h)
  have g := And.intro (w p) (And.intro (w q) (And.intro (w r) (w z)))
  simp only [Matrix.diagonal_mul,Function.comp_apply] at g
  have pr (M : Frame m ℂ) (N : Sq 2 ℂ) (i j) : (M*N) i j=M i 0*N 0 j+M i 1*N 1 j := by
    rw [Matrix.mul_apply,Fin.sum_univ_two]
  simp [pr,km,lm,cross] at g
  obtain ⟨⟨p₀,p₁⟩,⟨q₀,q₁⟩,⟨r₀,r₁⟩,s₀,s₁⟩ := g
  have b := (distinct_data a).1
  have e := eliminate (b i) (b i.swap) (u:=K 0 0) (v:=K 1 1) (h:=K 0 1)
    (s:=s) (e:=L 0 0) (f:=L 1 1) (g:=L 0 1) (t:=t) (x:=A i 0) (X:=A i 1)
    (y:=(Slice.Four.J m ℂ*A) i 0) (Y:=(Slice.Four.J m ℂ*A) i 1) (z:=B i 0) (Z:=B i 1)
    (w:=(Slice.Four.J m ℂ*B) i 0) (W:=(Slice.Four.J m ℂ*B) i 1)
    (by linear_combination p₀) (by linear_combination p₁)
    (by linear_combination q₀) (by linear_combination q₁)
    (by linear_combination r₀) (by linear_combination r₁)
    (by linear_combination s₀) (by linear_combination s₁)
  simp only [det_fin_two,Matrix.trace,diag_apply,Matrix.mul_apply,Fin.sum_univ_two,km,lm] at tr det
  simp only [pairRow,Sum.swap_swap,det_fin_two,km,lm,pow_two]
  have y := root_pair (u:=u) (v:=v) (i:=K 0 0*L 0 0+K 0 1*L 0 1)
    (j:=K 0 0*L 0 1+K 0 1*L 1 1) (k:=K 0 1*L 0 0+K 1 1*L 0 1)
    (l:=K 0 1*L 0 1+K 1 1*L 1 1)
    (by linear_combination tr) (by linear_combination det) occ e.1 e.2
  simpa only [pow_two] using y

end SP03.Series.Gauge.Plane
end

