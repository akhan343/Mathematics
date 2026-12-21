module
public import SP03.OrbitLength
public import SP03.RecycleComplete

/-! Upper and exact tests on all rows after the variable count is halved. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge.Plane.Pole.Compress
open Matrix PrimeLift PrimeFiber MvPolynomial Module
variable {m : ℕ} {K : Type} [Field K]

namespace Chart
open Window SP03.Certificate

variable (t : Chart (sparse m))

theorem border (n : ℕ) : GenericCount m n ↔ Complete t.rows n := by
  let : Module.Finite (Coeff m) (Alg t.rows) := t.finite
  rw [t.criterion,complete_iff]
  rfl

def score (d h : ℕ) := increment t.rows d h

theorem fixed_upper {d h : ℕ} (v : t.score (d+1) h=t.score d h) :
    edDegree m ≤ t.score d h :=
  t.length.symm.le.trans (one_sided (p:=t.rows) (d:=d) (h:=h) v)

theorem fixed_exact {d h : ℕ} (v : t.score (d+1) h=t.score d (h+1)) :
    edDegree m=t.score d (h+1) :=
  t.length.symm.trans (sound (t.quadratic d) v).2

theorem final_scores :
    ∃ a, ∀ d ≥ a, ∃ b, ∀ h ≥ b, t.score (d+1) h=edDegree m ∧
      t.score d h=edDegree m ∧ t.score d (h+1)=edDegree m := by
  let : Module.Finite (Coeff m) (Alg t.rows) := t.finite
  obtain ⟨a,e⟩ := terminates t.rows
  refine ⟨a,fun d l => ?_⟩
  obtain ⟨b,v⟩ := (e d l).2
  refine ⟨b+1,fun h y => ?_⟩
  have k : t.score (d+1) h=t.score d (h+1) := v h (by omega)
  have w := t.fixed_exact k
  have u := t.fixed_exact (d:=d) (h:=h-1) (v (h-1) (by omega))
  rw [Nat.sub_add_cancel (by omega : 1≤h)] at u
  exact ⟨k.trans w.symm,u.symm,w.symm⟩

theorem upper (n : ℕ) : edDegree m ≤ n ↔
    ∃ d h, t.score (d+1) h=t.score d h ∧ t.score d h ≤ n := by
  constructor
  · intro v
    obtain ⟨d,u⟩ := t.final_scores
    obtain ⟨h,p⟩ := u d le_rfl
    obtain ⟨a,b,_⟩ := p h le_rfl
    exact ⟨d,h,a.trans b.symm,b.le.trans v⟩
  rintro ⟨d,h,v,b⟩
  exact (t.fixed_upper v).trans b

theorem complete (n : ℕ) : GenericCount m n ↔
    ∃ d h, t.score (d+1) h=n ∧ t.score d (h+1)=n := by
  rw [generic_iff_degree]
  constructor
  · intro v
    obtain ⟨d,u⟩ := t.final_scores
    obtain ⟨h,p⟩ := u d le_rfl
    obtain ⟨a,_,b⟩ := p h le_rfl
    exact ⟨d,h,a.trans v,b.trans v⟩
  rintro ⟨d,h,a,b⟩
  exact (t.fixed_exact (d:=d) (h:=h) (a.trans b.symm)).trans b

theorem recycled (n : ℕ) :
    GenericCount m n ↔ ∃ d s h, (∀ i, t.rows i ∈ words (Reduced m) (Coeff m) (d+1)) ∧
      leftScore t.rows d s h=n ∧ rightScore t.rows d s h=n := by
  let : Module.Finite (Coeff m) (Alg t.rows) := t.finite
  rw [t.criterion,← recycled_iff t.rows n]
  rfl

theorem reused_upper {d : ℕ} {R : Space (Reduced m) (Coeff m)}
    (small : R ≤ words (Reduced m) (Coeff m) (d+1)) (base : Window.rows t.rows 0 ≤ R)
    (valid : R ≤ relations t.rows)
    (a : gain (words (Reduced m) (Coeff m) (d+1)) R=gain (words (Reduced m) (Coeff m) d) R) :
    edDegree m≤gain (words (Reduced m) (Coeff m) d) R := by
  obtain ⟨n,p,e,l⟩ := enlarged small base valid
  have k : increment p (d+1) 0=increment p d 0 := by
    rw [increment,increment,e]
    exact a
  have v := one_sided k
  unfold Alg at v
  rw [l,increment,e] at v
  exact t.length.symm.le.trans v

theorem four_tests (c : Chart (sparse 4)) :
    (GenericCount 4 31392 ↔ ∃ d h, c.score (d+1) h=31392 ∧ c.score d (h+1)=31392) ∧
    ((∃ d h, c.score (d+1) h=c.score d h ∧ c.score d h≤65663) →
      ¬∀ m, 1≤m → GenericCount m (prediction m)) := by
  refine ⟨c.complete _,fun v => sparse_disproof ?_⟩
  rw [sparse_dimension]
  exact Nat.lt_succ_of_le ((c.upper 65663).mpr v)

end Chart

end SP03.Series.Gauge.Plane.Pole.Compress
end
