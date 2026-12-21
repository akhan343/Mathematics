module
public import SP03.SimpleBound

/-! The actual ordinary-transpose equations as a polynomial family and
as a continuously differentiable square system. -/
@[expose] public section
noncomputable section
namespace SP03
open Matrix MvPolynomial
abbrev Entry (m : ℕ) := Idx m × Idx m
variable {m : ℕ} {σ : Type}

def flat (A : ComplexMat m) : Coords m := fun i => A i.1 i.2
@[simp] theorem matrix_flat (A : ComplexMat m) : matrixOf (flat A) = A := rfl
@[simp] theorem flat_matrix (x : Coords m) : flat (matrixOf x) = x := rfl
theorem flat_add (A B : ComplexMat m) : flat (A+B) = flat A + flat B := rfl
theorem flat_smul (a : ℂ) (A : ComplexMat m) : flat (a • A) = a • flat A := rfl

def polynomialForm (u x : Entry m → MvPolynomial σ ℂ) (i : Entry m) : MvPolynomial σ ℂ :=
  let U : Mat m (MvPolynomial σ ℂ) := of fun j k => u (j,k)
  let Z : Mat m (MvPolynomial σ ℂ) := of fun j k => x (j,k)
  let J := (std m ℂ).map (C : ℂ →+* MvPolynomial σ ℂ)
  let R := (U-Z)ᵀ * Z * J
  (Zᵀ * J * Z - J + (R+Rᵀ)) i.1 i.2

def fullFamily (m : ℕ) : Family (Entry m) (Entry m) :=
  polynomialForm (fun i => X (.inl i)) (fun i => X (.inr i))

def fixedQuadrics (u : Coords m) : Entry m → MvPolynomial (Entry m) ℂ :=
  polynomialForm (fun i => C (u i)) X

theorem run_full (u : Coords m) : runFamily (fullFamily m) u = fullSystem u := by
  funext x i
  simp only [runFamily,fullFamily,polynomialForm,fullSystem,residual,matrixOf,Matrix.mul_apply,
    Matrix.add_apply,Matrix.sub_apply,Matrix.transpose_apply,Matrix.of_apply,Matrix.map_apply,
    map_add,map_sub,map_mul,map_sum,eval_X,eval_C,Sum.elim_inl,Sum.elim_inr]

theorem eval_fixed (u x : Coords m) (i : Entry m) :
    eval x (fixedQuadrics u i) = fullSystem u x i := by
  simp only [fixedQuadrics,polynomialForm,fullSystem,residual,matrixOf,Matrix.mul_apply,
    Matrix.add_apply,Matrix.sub_apply,Matrix.transpose_apply,Matrix.of_apply,Matrix.map_apply,
    map_add,map_sub,map_mul,map_sum,eval_X,eval_C]

def maxDegree (A : Mat m (MvPolynomial σ ℂ)) (k : ℕ) :=
  ∀ i j, (A i j).totalDegree ≤ k

theorem deg_mul {A B : Mat m (MvPolynomial σ ℂ)} {j k : ℕ}
    (a : maxDegree A j) (b : maxDegree B k) : maxDegree (A * B) (j+k) := by
  intro i l
  rw [Matrix.mul_apply]
  exact totalDegree_finsetSum_le fun s _ =>
    (totalDegree_mul _ _).trans (Nat.add_le_add (a i s) (b s l))

theorem deg_trans {A : Mat m (MvPolynomial σ ℂ)} {k : ℕ}
    (a : maxDegree A k) : maxDegree Aᵀ k := fun i j => a j i

theorem deg_sub {A B : Mat m (MvPolynomial σ ℂ)} {k : ℕ}
    (a : maxDegree A k) (b : maxDegree B k) : maxDegree (A-B) k := fun i j =>
  (totalDegree_sub _ _).trans (max_le (a i j) (b i j))

theorem deg_add {A B : Mat m (MvPolynomial σ ℂ)} {k : ℕ}
    (a : maxDegree A k) (b : maxDegree B k) : maxDegree (A+B) k := fun i j =>
  (totalDegree_add _ _).trans (max_le (a i j) (b i j))

theorem form_degree (u x : Entry m → MvPolynomial σ ℂ)
    (a : ∀ i, (u i).totalDegree ≤ 1) (b : ∀ i, (x i).totalDegree ≤ 1)
    (i : Entry m) : (polynomialForm u x i).totalDegree ≤ 2 := by
  let U : Mat m (MvPolynomial σ ℂ) := of fun j k => u (j,k)
  let Z : Mat m (MvPolynomial σ ℂ) := of fun j k => x (j,k)
  let J := (std m ℂ).map (C : ℂ →+* MvPolynomial σ ℂ)
  have hu : maxDegree U 1 := fun j k => a (j,k)
  have hz : maxDegree Z 1 := fun j k => b (j,k)
  have hj : maxDegree J 0 := by intro j k; simp [J]
  have hr := deg_mul (deg_mul (deg_trans (deg_sub hu hz)) hz) hj
  have ha := deg_sub (deg_mul (deg_mul (deg_trans hz) hj) hz)
    (show maxDegree J 2 from fun j k => le_trans (hj j k) (by decide))
  exact deg_add ha (deg_add hr (deg_trans hr)) i.1 i.2

theorem fixed_degree (u : Coords m) (i : Entry m) :
    (fixedQuadrics u i).totalDegree ≤ 2 :=
  form_degree _ _ (fun _ => by simp) (fun _ => by simp) i

theorem full_degree (m : ℕ) (i : Entry m) :
    ((fullFamily m) i).totalDegree ≤ 2 :=
  form_degree _ _ (fun _ => by simp) (fun _ => by simp) i

theorem full_smooth (m : ℕ) :
    ContDiff ℂ 1 (fun p : Coords m × Coords m => fullSystem p.1 p.2) := by
  apply contDiff_pi.mpr
  intro i
  simp only [fullSystem,residual,matrixOf,Matrix.mul_apply,Matrix.add_apply,
    Matrix.sub_apply,Matrix.transpose_apply,Matrix.of_apply]
  fun_prop

theorem smooth_fixed (u : Coords m) : ContDiff ℂ 1 (fullSystem u) :=
  (full_smooth m).comp (f:=fun x : Coords m => (u,x))
    (show ContDiff ℂ 1 (fun x : Coords m => (u,x)) by fun_prop)

end SP03
end
