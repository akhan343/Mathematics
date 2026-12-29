module
public import TR31.FourTrail

/-! Glue the two endpoint certificates, allowing one proof in the divisible case.
The induction parameter for any invocation of the ordinary theorem is the
ambient dimension. -/
@[expose] public section
namespace TR31.Forest

theorem all_of_goal {p N : ℕ} (hp : 0 < p) (hn : p ≤ N)
    (l : Goal p N (criticalLow p N)) (h : Goal p N (criticalHigh p N)) (s : ℕ) :
    secantDim p N s = expectedDim p N s := by
  rw [secantDim_eq_secRank]
  apply congrArg (fun n : ℕ => (n : WithBot ℕ∞))
  change min _ _ ≤ _ at l h
  have hl := Nat.div_mul_le_self (N.choose p) (p*(N-p)+1)
  have hh : N.choose p ≤ criticalHigh p N*(p*(N-p)+1) := by
    let d := p*(N-p)
    have hm := Nat.mod_lt (N.choose p+d) (show 0 < d+1 by omega)
    have eq := Nat.div_add_mod (N.choose p+d) (d+1)
    rw [mul_comm] at eq
    change _ ≤ (N.choose p+d)/(d+1)*(d+1)
    omega
  unfold criticalLow at l
  rw [min_eq_right hl] at l
  rw [min_eq_left hh] at h
  exact of_critical p N hp hn l h s

namespace Quartic

def Span (lo hi : ℕ) : Prop := ∀ _r : Inputs, Prior 4 lo → Prior 4 hi

def endpoints (n a b : ℕ) :=
  let m := Layered.fast n 4
  let k := 4*(n-4)
  decide (12 ≤ n ∧ m/(k+1)=a ∧ (m+k)/(k+1)=b)

theorem advance (n a b : ℕ) (e : endpoints n a b)
    (l : Inputs → Prior 4 n → Goal 4 n a)
    (h : Inputs → Prior 4 n → Goal 4 n b) : Span n (n+1) := by
  simp only [endpoints,Layered.fast_eq,decide_eq_true_eq] at e
  obtain ⟨en,rfl,rfl⟩ := e
  intro r pr p N hp hb hn hd ht s
  by_cases hN : N=n
  · subst N
    rcases (show p=3 ∨ p=4 by omega) with rfl|rfl
    · exact r.cubic _ _ en
    exact all_of_goal (by decide) (by omega) (l r pr) (h r pr) s
  · exact pr p N hp hb hn hd (by omega) s

theorem link {i j k : ℕ} (x : Span i j) (y : Span j k) : Span i k := fun r h =>
  y r (x r h)

end Quartic
end TR31.Forest
