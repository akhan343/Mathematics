module
public import SP03.WindowCompleteness
public import SP03.Count

/-! An all-rank formula using only polynomial rows and rank increments
over the symbolic data field. The unbounded search terminates. -/
@[expose] public section
noncomputable section
namespace SP03.Window
open MvPolynomial Module Submodule Matrix
variable {ι K : Type} [Field K] {m : ℕ}

theorem const_mem (a : K) (d : ℕ) : (C a : P ι K) ∈ words ι K d := by
  rw [← mul_one (C a),← MvPolynomial.smul_eq_C_mul]
  exact (words ι K d).smul_mem _ (one_word _)

theorem mul_const {f : P ι K} {d : ℕ} (h : f ∈ words ι K d) (a : K) :
    f * C a ∈ words ι K d := by
  rw [mul_comm,← MvPolynomial.smul_eq_C_mul]
  exact (words ι K d).smul_mem _ h

theorem var_mem (i : ι) : (X i : P ι K) ∈ words ι K 1 := by
  have e := times (one_word (K:=K) 0) i
  rw [mul_one] at e
  exact e

theorem two_steps (d : ℕ) (i : Entry m) :
    symbolicEquations m i ∈ words (Entry m) (DataField m) (d+2) := by
  let V := words (Entry m) (DataField m)
  have k : V 2 ≤ V (d+2) := increasing _ (by omega : 2 ≤ d+2)
  apply k
  simp only [symbolicEquations,Matrix.add_apply,Matrix.sub_apply,Matrix.transpose_apply,
    Matrix.mul_apply,Matrix.map_apply,Matrix.of_apply]
  refine (V 2).add_mem ((V 2).sub_mem ?_ (const_mem _ _)) ((V 2).add_mem ?_ ?_)
  · refine Submodule.sum_mem _ (fun j _ => ?_)
    rw [mul_comm]
    exact times (Submodule.sum_mem _ (fun l _ => mul_const (var_mem _) _)) _
  all_goals
    refine Submodule.sum_mem _ (fun j _ => mul_const (Submodule.sum_mem _ (fun l _ => ?_)) _)
    rw [mul_comm]
    exact times ((V 1).sub_mem (const_mem _ _) (var_mem _)) _

def score (m d h : ℕ) := increment (symbolicEquations m) d h
def stop (m d h : ℕ) := score m (d+1) h=score m d (h+1)

theorem exact_stop {d h : ℕ} (s : stop m d h) : GenericCount m (score m d (h+1)) :=
  (symbolic_count _ _).mpr (sound (two_steps d) s).2

theorem eventual (m : ℕ) : ∃ a, ∀ d ≥ a, ∃ b, ∀ h ≥ b, stop m d h := by
  let : Module.Finite (DataField m) (GenericRing m) := function_field_finite _
  obtain ⟨a,e⟩ := terminates (symbolicEquations m)
  exact ⟨a,fun d l => (e d l).2⟩

theorem search (m : ℕ) : ∃ n, ∃ d ≤ n, stop m d (n-d) := by
  obtain ⟨d,e⟩ := eventual m
  obtain ⟨h,s⟩ := e d le_rfl
  exact ⟨d+h,d,Nat.le_add_right _ _,by simpa using s h le_rfl⟩

open Classical in
def first (m : ℕ) := Nat.find (search m)

open Classical in
def cutoff (m : ℕ) := Nat.find (Nat.find_spec (search m))

def rankFormula (m : ℕ) := score m (cutoff m) (first m - cutoff m + 1)

theorem rank_formula (m : ℕ) : GenericCount m (rankFormula m) := by
  classical
  exact exact_stop (Nat.find_spec (Nat.find_spec (search m))).2

theorem characterize (m a : ℕ) : GenericCount m a ↔
    ∃ d h, score m (d+1) h=a ∧ score m d (h+1)=a := by
  constructor
  · intro c
    obtain ⟨n,d,_,s⟩ := search m
    have k := generic_unique (exact_stop s) c
    exact ⟨d,n-d,Eq.trans s k,k⟩
  · rintro ⟨d,h,u,v⟩
    exact v ▸ exact_stop (m:=m) (d:=d) (h:=h) (u.trans v.symm)

theorem rank_four : GenericCount 4 31392 ↔
    ∃ d h, score 4 (d+1) h=31392 ∧ score 4 d (h+1)=31392 := characterize _ _

end SP03.Window
end
