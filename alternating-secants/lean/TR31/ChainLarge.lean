module
public import TR31.ChainGeometry
public import TR31.ChainBounds
public import TR31.FourChain

/-! Unconditional bounds in the two remaining exterior degrees. -/
@[expose] public section
namespace TR31.Large

theorem plan_ok {p q s : ℕ} (hp : 4 ≤ p) (hq : 6 ≤ q) (plan : ChainPlan p q s) :
    min ((p+q).choose p) (s*(p*q+1)) ≤ secRank p (p+q) s := by
  by_cases h : p=4
  · subst p
    exact secRank_four_of_chain Transfer.four_chain hq plan
  · exact secRank_of_chain (by omega) hq plan

theorem all_of_bounds {p q : ℕ} (hp : 4 ≤ p) (hq : 6 ≤ q)
    (h : ∀ {s}, s*(p*q+1) ≤ (p+q).choose p + (p*q+1) →
      (p+q).choose p ≤ s*(p*q+1) + (p*q+1) → Bounds p q s) (s : ℕ) :
    secantDim p (p+q) s = expectedDim p (p+q) s := by
  have exists_plan : ∀ {s}, s*(p*q+1) ≤ (p+q).choose p + (p*q+1) →
      (p+q).choose p ≤ s*(p*q+1) + (p*q+1) → Nonempty (ChainPlan p q s) :=
    fun l r => chainPlan_exists hp hq (h l r) l r
  rw [secantDim_eq_secRank]
  apply congrArg (fun n : ℕ => (n : WithBot ℕ∞))
  apply of_critical p (p+q) (by omega) (by omega)
  · rw [Nat.add_sub_cancel_left]
    let m := (p+q).choose p
    let d := p*q+1
    have hd : 0 < d := by unfold d; omega
    have lt : m < (m/d+1)*d := (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self _)
    have e : criticalLow p (p+q) = m/d := by simp [criticalLow,m,d]
    rw [e]
    have he := Nat.div_mul_le_self m d
    rw [add_mul,one_mul] at lt
    obtain ⟨P⟩ := exists_plan (s:=m/d) (by change _ ≤ m+d; unfold d at *; omega) lt.le
    exact (min_eq_right he).ge.trans (plan_ok hp hq P)
  · let m := (p+q).choose p
    let d := p*q+1
    have hd : 0 < d := by unfold d; omega
    let u := (m+p*q)/d
    have ht : m+p*q < (u+1)*d := (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self _)
    rw [add_mul,one_mul] at ht
    have h₁ : u*d ≤ m+d := (Nat.div_mul_le_self _ d).trans (by unfold d; omega)
    have h₂ : m ≤ u*d := by unfold d at *; omega
    obtain ⟨P⟩ := exists_plan h₁ (by change m ≤ u*d+d; omega)
    have e : criticalHigh p (p+q) = u := by simp [criticalHigh,m,d,u]
    rw [e]
    exact (min_eq_left h₂).ge.trans (plan_ok hp hq P)

theorem four (N s : ℕ) (hn : 4096 ≤ N) :
    secantDim 4 N s = expectedDim 4 N s := by
  obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le (show 4 ≤ N by omega)
  exact all_of_bounds (by decide) (by omega) (bounds4 (by omega)) s

theorem five (N s : ℕ) (hn : 256 ≤ N) :
    secantDim 5 N s = expectedDim 5 N s := by
  obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le (show 5 ≤ N by omega)
  exact all_of_bounds (by decide) (by omega) (bounds5 (by omega)) s

#print axioms plan_ok
#print axioms four
#print axioms five
end TR31.Large
