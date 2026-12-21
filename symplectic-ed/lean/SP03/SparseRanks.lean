module
public import SP03.SparseDegree
public import SP03.GenericRanks

/-! One-sided and exact certificates in the smaller coefficient field. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge.Plane
open Matrix


namespace Pole
open MvPolynomial PrimeFiber
variable {m n k : ℕ}


open Window SP03.Certificate Module Submodule

def sparseRows (m : ℕ) := PrimeFiber.equations (sparse m)
def sparseScore (m d h : ℕ) := increment (sparseRows m) d h

theorem sparse_complete (m n : ℕ) : GenericCount m n ↔ Complete (sparseRows m) n := by
  let : Module.Finite (Coeff m) (Alg (sparseRows m)) := sparse_finite m
  rw [complete_iff,sparse_criterion]
  rfl

theorem sparse_two_steps (d : ℕ) (i : Entry m) :
    sparseRows m i ∈ words (Entry m) (Coeff m) (d+2) := by
  let V := words (Entry m) (Coeff m)
  have k : V 2 ≤ V (d+2) := increasing _ (by omega : 2 ≤ d+2)
  apply k
  have j : -Matrix.J (Fin m) (PrimeFiber.Pol m (Coeff m)) = C.mapMatrix (std m (Coeff m)) := by
    rw [std,map_neg,RingHom.mapMatrix_apply,Matrix.map_J]
  simp only [sparseRows,PrimeFiber.equations,PrimeLift.eqs,j,constMat,PrimeFiber.generic,
    RingHom.mapMatrix_apply,Matrix.add_apply,Matrix.sub_apply,Matrix.transpose_apply,
    Matrix.mul_apply,Matrix.map_apply,Matrix.of_apply]
  refine (V 2).add_mem ((V 2).sub_mem ?_ (const_mem _ _)) ((V 2).add_mem ?_ ?_)
  · refine Submodule.sum_mem _ (fun j _ => ?_)
    rw [mul_comm]
    exact times (Submodule.sum_mem _ (fun l _ => mul_const (var_mem _) _)) _
  all_goals
    refine Submodule.sum_mem _ (fun j _ => mul_const (Submodule.sum_mem _ (fun l _ => ?_)) _)
    rw [mul_comm]
    exact times ((V 1).sub_mem (const_mem _ _) (var_mem _)) _

theorem scores_exact {d h : ℕ} (t : sparseScore m (d+1) h=sparseScore m d (h+1)) :
    edDegree m=sparseScore m d (h+1) :=
  (sparse_dimension m).symm.trans (sound (p:=sparseRows m) (sparse_two_steps d) t).2

theorem scores_eventual (m : ℕ) : ∃ a, ∀ d ≥ a, ∃ b, ∀ h ≥ b,
    sparseScore m (d+1) h=sparseScore m d (h+1) := by
  let : Module.Finite (Coeff m) (Alg (sparseRows m)) := sparse_finite m
  obtain ⟨a,e⟩ := terminates (sparseRows m)
  exact ⟨a,fun d l => (e d l).2⟩

theorem two_scores (m n : ℕ) : GenericCount m n ↔
    ∃ d h, sparseScore m (d+1) h=n ∧ sparseScore m d (h+1)=n := by
  rw [generic_iff_degree]
  constructor
  · intro g
    obtain ⟨d,e⟩ := scores_eventual m
    obtain ⟨h,v⟩ := e d le_rfl
    have a := v h le_rfl
    have b := (scores_exact a).symm.trans g
    exact ⟨d,h,a.trans b,b⟩
  rintro ⟨d,h,v,w⟩
  exact (scores_exact (m:=m) (d:=d) (h:=h) (v.trans w.symm)).trans w

theorem one_sided {ι ρ K : Type} [Field K] [Fintype ι] [Fintype ρ] {p : ρ → Window.P ι K} {d h : ℕ}
    (v : increment p (d+1) h=increment p d h) : finrank K (Alg p) ≤ increment p d h := by
  let : Module.Finite K (words ι K (d+1)) := Module.Finite.iff_fg.mpr (fg_words _)
  let : Module.Finite K (Window.rows p h) := Module.Finite.iff_fg.mpr (fg_rows _)
  obtain ⟨B,s,_,r,f⟩ := agreement
    (show words ι K d ≤ words ι K (d+1) from increasing _ (Nat.le_succ _))
    (le_refl (Window.rows p h)) v
  let : Module.Finite K B := Module.Finite.iff_fg.mpr ((fg_words _).of_le s)
  have b := full_span s r
  have a : Function.Surjective (toAlg B p) := by
    intro q
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mkₐ_surjective K (Ideal.span (Set.range p)) q
    obtain ⟨y,k,z,l,rfl⟩ := mem_sup.mp (show x ∈ B ⊔ relations p by rw [b]; trivial)
    refine ⟨⟨y,k⟩,?_⟩
    change SP03.Certificate.proj p y=SP03.Certificate.proj p (y+z)
    have e : SP03.Certificate.proj p z=0 := Ideal.Quotient.eq_zero_iff_mem.mpr l
    rw [map_add,e,add_zero]
  exact (LinearMap.finrank_le_finrank_of_surjective a).trans f.le

theorem sparse_upper {d h : ℕ} (v : sparseScore m (d+1) h=sparseScore m d h) :
    edDegree m ≤ sparseScore m d h :=
  (sparse_dimension m).symm.le.trans (one_sided (p:=sparseRows m) (d:=d) (h:=h) v)

theorem sparse_strict {d h : ℕ} (v : sparseScore 4 (d+1) h=sparseScore 4 d h)
    (b : sparseScore 4 d h < 65664) :
    ¬∀ m, 1≤m → GenericCount m (prediction m) :=
  sparse_disproof (by rw [sparse_dimension]; exact (sparse_upper v).trans_lt b)


theorem constant_scores (m : ℕ) : ∃ a, ∀ d ≥ a, ∃ b, ∀ h ≥ b,
    sparseScore m (d+1) h=edDegree m ∧ sparseScore m d h=edDegree m := by
  obtain ⟨a,u⟩ := scores_eventual m
  refine ⟨a,fun d l => ?_⟩
  obtain ⟨b,v⟩ := u d l
  refine ⟨b+1,fun h y => ?_⟩
  have t := v h (by omega)
  have t' := v (h-1) (by omega)
  have f := scores_exact t'
  rw [Nat.sub_add_cancel (by omega : 1 ≤ h)] at f
  exact ⟨t.trans (scores_exact t).symm,f.symm⟩

theorem upper_iff_scores (m n : ℕ) : edDegree m≤n ↔
    ∃ d h, sparseScore m (d+1) h=sparseScore m d h ∧ sparseScore m d h≤n := by
  constructor
  · intro t
    obtain ⟨d,w⟩ := constant_scores m
    obtain ⟨h,q⟩ := w d le_rfl
    obtain ⟨a,b⟩ := q h le_rfl
    exact ⟨d,h,a.trans b.symm,b.le.trans t⟩
  rintro ⟨d,h,v,b⟩
  exact (sparse_upper v).trans b

end Pole

end SP03.Series.Gauge.Plane
end

