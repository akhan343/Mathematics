module
public import SP03.PrimeSystem

/-! Lifting a simple zero one power of the prime at a time, using the
full linearization. The correction is performed over the prime field. -/
@[expose] public section
noncomputable section
namespace SP03.PrimeLift
open Matrix
variable {m p : ℕ}

def reduce (p : ℕ) := (Int.castRingHom (ZMod p)).mapMatrix (m:=Idx m)
theorem pull (A : Mat m (ZMod p)) : ∃ H : Mat m ℤ, reduce p H=A := by
  refine ⟨A.map (ZMod.cast : ZMod p → ℤ),Matrix.ext fun i j => ?_⟩
  exact ZMod.intCast_zmod_cast _

theorem divisible {A : Mat m ℤ} (h : reduce p A=0) : ∃ Q : Mat m ℤ, A=(p:ℤ) • Q := by
  have u (i j) : (p:ℤ) ∣ A i j :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      (congrArg (fun M : Mat m (ZMod p) => M i j) h)
  choose q e using u
  exact ⟨of q,Matrix.ext fun i j => by simp [e]⟩

theorem reduce_smul (q r : ℕ) (H : Mat m ℤ) :
    reduce q ((p:ℤ)^r • H)=(p:ZMod q)^r • reduce q H := by
  ext i j
  change (((p:ℤ)^r * H i j : ℤ) : ZMod q)=(p:ZMod q)^r * (H i j : ZMod q)
  simp

def Valid (U : Mat m ℤ) (X : Mat m (ZMod p)) (n : ℕ) (A : Mat m ℤ) :=
  reduce p A=X ∧ ∃ Q : Mat m ℤ, eqs U A=(p:ℤ)^(n+1) • Q

variable {U : Mat m ℤ} {X : Mat m (ZMod p)} {n : ℕ}

theorem start (s : Simple (reduce p U) X) : ∃ A, Valid U X 0 A := by
  obtain ⟨A,a⟩ := pull X
  have e : reduce p (eqs U A)=0 := by rw [reduce,eqs_map]; exact a.symm ▸ s.1
  obtain ⟨Q,h⟩ := divisible e
  exact ⟨A,a,Q,by simpa using h⟩

variable [Fact p.Prime]

theorem improve (s : Simple (reduce p U) X) {A : Mat m ℤ} (h : Valid U X n A) :
    ∃ B, Valid U X (n+1) B ∧ ∃ H : Mat m ℤ, B=A+(p:ℤ)^(n+1) • H := by
  obtain ⟨a,Q,e⟩ := h
  obtain ⟨W,w⟩ := LinearMap.surjective_of_injective (jac_inj s.2) (-reduce p Q)
  obtain ⟨H,b⟩ := pull W
  have t : reduce p (Q + slope U A H) = 0 := by
    rw [map_add,reduce,slope_map]
    change reduce p Q + slope (reduce p U) (reduce p A) (reduce p H) = 0
    rw [a,b,show slope _ _ W = _ from w,add_neg_cancel]
  obtain ⟨V,u⟩ := divisible t
  refine ⟨A+(p:ℤ)^(n+1) • H,⟨?_,V+(p:ℤ)^n • quadratic H,?_⟩,H,rfl⟩
  · rw [map_add,a,reduce_smul,ZMod.natCast_self,zero_pow (by omega),zero_smul,add_zero]
  · rw [expansion,e,← smul_add,u,smul_smul,smul_add,smul_smul,← pow_add,← pow_mul,
      ← pow_succ,show (n+1)*2=n+1+1+n by omega]

theorem tower (s : Simple (reduce p U) X) :
    ∃ A : ℕ → Mat m ℤ, (∀ n, Valid U X n (A n)) ∧
      ∀ n, ∃ H : Mat m ℤ, A (n+1)=A n+(p:ℤ)^(n+1) • H := by
  obtain ⟨B,h⟩ := start s
  let F (n : ℕ) (x : {A // Valid U X n A}) : {A // Valid U X (n+1) A} :=
    ⟨(improve s x.property).choose,(improve s x.property).choose_spec.1⟩
  let a : ∀ n, {A // Valid U X n A} := Nat.rec (motive:=fun n => {A // Valid U X n A}) ⟨B,h⟩ F
  exact ⟨fun n => (a n).val,fun n => (a n).property,
    fun n => (improve s (a n).property).choose_spec.2⟩

end SP03.PrimeLift
