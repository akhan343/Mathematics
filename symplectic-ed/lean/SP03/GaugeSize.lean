module
public import SP03.GaugeQuotient

/-! Degree estimates for the unsaturated rows. Only the two square
errors are used in the upper bound. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge
open Matrix
variable {m r : ℕ}

open MvPolynomial
variable {ι κ ν σ : Type} {k l : ℕ}
abbrev Pol (σ : Type) := MvPolynomial σ ℂ

def deg (A : Matrix ι κ (Pol σ)) (k : ℕ) := ∀ i j, (A i j).totalDegree ≤ k

theorem deg.tr {A : Matrix ι κ (Pol σ)} (b : deg A k) : deg Aᵀ k := fun i j => b j i

theorem deg.mul [Fintype κ] {A : Matrix ι κ (Pol σ)} {B : Matrix κ ν (Pol σ)}
    (a : deg A k) (b : deg B l) : deg (A*B) (k+l) := by
  intro i j
  rw [Matrix.mul_apply]
  exact totalDegree_finsetSum_le fun s _ =>
    (totalDegree_mul _ _).trans (Nat.add_le_add (a i s) (b s j))

theorem deg.const (A : Matrix ι κ ℂ) : deg (A.map (C : ℂ →+* Pol σ)) 0 := by
  intro i j
  simp

theorem deg.add {A B : Matrix ι κ (Pol σ)} (a : deg A k) (b : deg B k) :
    deg (A+B) k := fun i j => (totalDegree_add _ _).trans (max_le (a i j) (b i j))

theorem deg.sub {A B : Matrix ι κ (Pol σ)} (a : deg A k) (b : deg B k) :
    deg (A-B) k := fun i j => (totalDegree_sub _ _).trans (max_le (a i j) (b i j))

theorem deg.neg {A : Matrix ι κ (Pol σ)} (a : deg A k) : deg (-A) k := by
  intro i j
  rw [Matrix.neg_apply,totalDegree_neg]
  exact a i j

theorem deg.raise {A : Matrix ι κ (Pol σ)} (a : deg A k) (u : k ≤ l) :
    deg A l := fun i j => (a i j).trans u

theorem deg.scale {A : Matrix ι κ (Pol σ)} (a : deg A k) {c : Pol σ} (u : c.totalDegree ≤ l) :
    deg (c • A) (l+k) := fun i j => (totalDegree_mul _ _).trans (Nat.add_le_add u (a i j))

theorem deg.det [Fintype ι] [DecidableEq ι] {A : Matrix ι ι (Pol σ)} (a : deg A 1) :
    A.det.totalDegree ≤ Fintype.card ι := by
  rw [det_apply']
  apply totalDegree_finsetSum_le
  intro s _
  refine (totalDegree_mul _ _).trans ?_
  have t (a : ℤ) : (a : Pol σ).totalDegree=0 := by
    rw [← map_intCast (C : ℂ →+* Pol σ),totalDegree_C]
  rw [t,zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  simpa using Finset.sum_le_sum (s:=Finset.univ) fun i _ => a (s i) i

theorem deg.cr [Fintype ι] [DecidableEq ι] {A : Matrix ι ι (Pol σ)} (a : deg A 1)
    {v : ι → Pol σ} (b : ∀ j, (v j).totalDegree ≤ 1) (i : ι) :
    ((A.adjugate *ᵥ v) i).totalDegree ≤ Fintype.card ι := by
  rw [← Matrix.cramer_eq_adjugate_mulVec,Matrix.cramer_apply]
  apply deg.det
  intro j k
  rw [updateCol_apply]
  split
  · exact b j
  · exact a j k

theorem deg.ts {A : Mat m (Pol σ)} {B : Sq r (Pol σ)} (a : deg A 0) (b : deg B 1) :
    deg (twoSided A B) 1 := fun i j => (totalDegree_mul _ _).trans
      ((Nat.add_le_add (a i.1 j.1) (b j.2 i.2)).trans (by decide))

theorem deg.id [DecidableEq ι] : deg (1 : Matrix ι ι (Pol σ)) 0 := by
  intro i j
  rw [Matrix.one_apply]
  split <;> simp

theorem operator_deg {J U P : Mat m (Pol σ)} {K L S T : Sq r (Pol σ)}
    (j : deg J 0) (u : deg U 0) (a : deg P 0) (b : deg K 1) (c : deg L 1)
    (s : deg S 1) (t : deg T 1) : deg (operator J U P K L S T) 1 := by
  have w : deg (1 : Sq r (Pol σ)) 1 := deg.id.raise (by decide)
  rintro (i|i) (k|k)
  · exact ((deg.id.ts b).add (j.ts s) |>.add (a.ts w)) i k
  · exact (u.ts w).neg i k
  · exact (u.tr.ts w).neg i k
  · exact ((deg.id.ts c).add (j.ts t)) i k

theorem error_deg {J : Mat m (Pol σ)} {A : Tall m r (Pol σ)}
    {K : Sq r (Pol σ)} {d : Pol σ} (j : deg J 0) (b : deg A k) (u : deg K 1)
    (g : d.totalDegree ≤ k) : deg (error J A d K) (2*k+1) := by
  have p : (d^2).totalDegree ≤ 2*k := (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ g)
  exact (((b.tr.mul b).raise (by omega)).sub (u.scale p)).add
    (((b.tr.mul j).mul b).raise (by omega))

theorem error_bounds {J U : Mat m (Pol σ)} {E : Tall m r (Pol σ)}
    {X Y : Sq r (Pol σ)} {a : Pol σ} (j : deg J 0) (u : deg U 0)
    (e : deg E 0) (s : a.totalDegree ≤ 0) (x : deg X 1) (y : deg Y 1) :
    deg (program J U E a X Y).2.1 (8*m*r+1) ∧ deg (program J U E a X Y).2.2 (8*m*r+1) := by
  have b := (x.add x.tr).scale s
  have c := (y.add y.tr).scale s
  have op := operator_deg j u (e.mul e.tr) b c ((x.sub x.tr).scale s) ((y.sub y.tr).scale s)
  have q (i : Row m r) : (join E 0 i).totalDegree ≤ 1 := by
    cases i with
    | inl i => exact (e i.1 i.2).trans (by decide)
    | inr i => simp [join,line]
  have w : 8*m*r=2*Fintype.card (Row m r) := by
    simp [Row,Cell,Idx]
    ring
  rw [w]
  exact ⟨error_deg j (fun i k => op.cr q (.inl (i,k))) c op.det,
    error_deg j (fun i k => op.cr q (.inr (i,k))) b op.det⟩

def plain (E : Thin m r) (U : ComplexMat m) (i : Letter r) : Pol (Letter r) :=
  if i.1 then (polynomials E U).2.1 i.2.1 i.2.2 else (polynomials E U).2.2 i.2.1 i.2.2

theorem plain_degree (E : Thin m r) (U : ComplexMat m) (i : Letter r) :
    (plain E U i).totalDegree ≤ 8*m*r+1 := by
  have p : deg (polynomials E U).2.1 (8*m*r+1) ∧ deg (polynomials E U).2.2 (8*m*r+1) :=
    error_bounds (deg.const _) (deg.const _) (deg.const _) (by simp)
      (by intro i j; simp) (by intro i j; simp)
  unfold plain
  split
  · exact p.1 _ _
  · exact p.2 _ _

end SP03.Series.Gauge
end
