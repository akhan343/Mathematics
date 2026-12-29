module
public import FR11.HopfDependent

/-! # Generic avoided collisions by algebraic independence -/

@[expose] public section
noncomputable section
namespace FR11.Hopf.Generic
open Four

variable {n k r : ℕ}

abbrev Indices (n k r : ℕ) := (Fin k ⊕ Fin r) × Fin n × Fin 4

def parameters (A : Fin k → Vec n) (D : Fin r → Vec n) (i : Indices n k r) : ℝ :=
  System.coord (Sum.elim A D i.1 i.2.1) i.2.2

theorem exists_parameters (n k r : ℕ) :
    ∃ (A : Fin k → Vec n) (D : Fin r → Vec n), AlgebraicIndependent ℚ (parameters A D) := by
  obtain ⟨f,hf⟩ := exists_independent (Indices n k r)
  let A : Fin k → Vec n := fun i j => System.coord.symm (fun t => f (.inl i,j,t))
  let D : Fin r → Vec n := fun i j => System.coord.symm (fun t => f (.inr i,j,t))
  have he : parameters A D = f := by
    funext i
    rcases i with ⟨i|i,j,t⟩ <;> simp [parameters,A,D]
  exact ⟨A,D,he.symm ▸ hf⟩

variable {A : Fin k → Vec n} {D : Fin r → Vec n}

theorem parameters_lower (h : AlgebraicIndependent ℚ (parameters A D)) {s : ℕ}
    (hc : Cost s (fun K => (∀ i, All K (A i)) ∧ ∀ i, All K (D i))) :
    (k+r)*(n*4) ≤ s := by
  have h' : Cost s (fun K => ∀ i, parameters A D i ∈ K) := by
    apply hc.map
    rintro K ⟨hA,hD⟩ ⟨i|i,j,t⟩
    · exact (known_iff _ _).mp (hA i j) t
    · exact (known_iff _ _).mp (hD i j) t
  simpa [Indices] using independent_lower h h'

private theorem arithmetic_independent (hn : 2 ≤ n) (hk : 8*n-4 ≤ 3*k+r) :
    (n-1)*4 + ((n-1)*4+3) + (k*((n-2)*4+5) + r*((n-2)*4+7)) < (k+r)*(n*4) := by
  have ha : (n-1)*4 + ((n-1)*4+3) < 3*k+r := by omega
  have hb : (n-2)*4+5+3 = n*4 := by omega
  calc
    _ < 3*k+r + (k*((n-2)*4+5) + r*((n-2)*4+7)) := Nat.add_lt_add_right ha _
    _ = k*((n-2)*4+5+3) + r*((n-2)*4+7+1) := by ring
    _ = _ := by rw [hb,add_mul]

private theorem arithmetic_dependent (hn : 2 ≤ n) (hk : 2*n ≤ k) :
    (n-1)*4 + (4+(k-1)*2) + k*((n-1)*4) + r*(n*4) < (k+r)*(n*4) := by
  have ha : (n-1)*4 + (4+(k-1)*2) < k*4 := by omega
  have hb : (n-1)*4 + 4 = n*4 := by omega
  calc
    _ < k*4 + k*((n-1)*4) + r*(n*4) := Nat.add_lt_add_right (Nat.add_lt_add_right ha _) _
    _ = k*((n-1)*4+4) + r*(n*4) := by ring
    _ = _ := by rw [hb,add_mul]

theorem normalized_avoidance (hn : 2 ≤ n) (hk : 2*n ≤ k) (hr : 8*n-4 ≤ 3*k+r)
    (h : AlgebraicIndependent ℚ (parameters A D))
    {X Y : Vec n} {j s : Fin n} {t : Fin 4}
    (hx : X j = 1) (hy : System.coord (Y s) t = 1)
    (hb : ∀ i, cross I (eval (A i) X) (eval (A i) Y) = 0)
    (hd : ∀ i, scalar (D i) X Y = 0) : False := by
  by_cases he : ∃ l, residual X Y j l ≠ 0
  · obtain ⟨l,hl⟩ := he
    exact (arithmetic_independent hn hr).not_ge
      (parameters_lower h (pay_independent A D hx hl hy hb hd))
  push Not at he
  have hY : Y ≠ 0 := by intro hz; simp [hz] at hy
  have hc := (pay_dependent A hx hY he hb).merge
    (Cost.allFin (P := fun i K => All K (D i)) (fun i => pay_all (D i)))
  exact (arithmetic_dependent hn hk).not_ge (parameters_lower h hc)

theorem avoids (hn : 2 ≤ n) (hk : 2*n ≤ k) (hr : 8*n-4 ≤ 3*k+r)
    (h : AlgebraicIndependent ℚ (parameters A D))
    (X Y : Vec n) (hb : ∀ i, cross I (eval (A i) X) (eval (A i) Y) = 0)
    (hd : ∀ i, scalar (D i) X Y = 0) : X = 0 ∨ Y = 0 := by
  by_contra! hne
  obtain ⟨j,hj⟩ : ∃ j, X j ≠ 0 := Function.ne_iff.mp hne.1
  obtain ⟨s,hs⟩ : ∃ s, Y s ≠ 0 := Function.ne_iff.mp hne.2
  let z := (X j)⁻¹
  have hx : right X z j = 1 := mul_inv_cancel₀ hj
  have hv : System.coord (right Y z s) ≠ 0 := fun he =>
    mul_ne_zero hs (inv_ne_zero hj) (System.coord.injective (he.trans (map_zero _).symm))
  obtain ⟨t,ht⟩ : ∃ t, System.coord (right Y z s) t ≠ 0 := Function.ne_iff.mp hv
  let c := (System.coord (right Y z s) t)⁻¹
  have hy : System.coord ((c • right Y z) s) t = 1 := by
    rw [Pi.smul_apply,map_smul,Pi.smul_apply,smul_eq_mul]
    exact inv_mul_cancel₀ ht
  apply normalized_avoidance hn hk hr h hx hy
  · intro i
    rw [eval_vec_smul,cross_comm,cross_smul_left,cross_comm,eval_right,eval_right,
      cross_right,hb,mul_zero,zero_mul,smul_zero]
  · intro i
    rw [scalar_comm,scalar_scale,scalar_comm,scalar_right,hd,mul_zero,mul_zero]

#print axioms avoids
#print axioms exists_parameters

end FR11.Hopf.Generic
