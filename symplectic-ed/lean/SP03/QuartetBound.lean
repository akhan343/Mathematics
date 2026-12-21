module
public import SP03.QuartetBridge

/-! A four-step recurrence with an independent diagonal list in every rank. -/
@[expose] public section
noncomputable section
namespace SP03.Quartet
open Matrix Matching
open Triple.Packets (mobile_tail double with_one)
variable {m n i j k : ℕ}


def mult (n : ℕ) := if n≤1 then 384 else 64

def seq : ℕ → ℕ
  | 0 => 1
  | 1 => 4
  | 2 => 24
  | 3 => 544
  | n+4 => 4*seq (n+3)+((n+3)*(8*seq (n+2))+(n+3).choose 2*(mult n*seq (n+1))+
    (n+3).choose 3*(512*seq n))

def surplus (n : ℕ) := (n+3)*(8*seq (n+2))+(n+3).choose 2*(mult n*seq (n+1))+
  (n+3).choose 3*(512*seq n)

theorem step (a : Supply n (seq n)) (b : Supply (n+1) (seq (n+1)))
    (c : Supply (n+2) (seq (n+2))) :
    bridges 1 (n+4) (surplus n) := by
  refine groups (j:=mult n*seq (n+1)) c ?_ a
  by_cases k : n≤1
  · interval_cases n
    · exact mobile_tail tiles_one
    · exact mobile_tail Triple.Packets.two
  rw [mult,ite_eq_right k]
  exact fun _ h => Fan.at_front Triple.Packets.family h b

theorem lists (n : ℕ) : Supply n (seq n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => exact diagonal_points 0
    | 1 => exact diagonal_points 1
    | 2 => exact diagonal_points 2
    | 3 => exact Triple.Packets.three
    | m+4 =>
      rw [seq]
      exact with_one (ih (m+3) (by omega))
        (step (ih m (by omega)) (ih (m+1) (by omega)) (ih (m+2) (by omega)))

theorem gain (n : ℕ) : 4*edDegree (n+3)+surplus n ≤ edDegree (n+4) := by
  have u := step (lists n) (lists (n+1)) (lists (n+2))
  rw [show n+4=1+(n+2+1) by omega] at u ⊢
  exact Triple.count_bridges (n:=n+2) u

theorem lower (n : ℕ) : seq n ≤ edDegree n := by
  obtain ⟨d,h,_,_⟩ := independent_on_open (P:=fun _ : Idx n → ℂ => True)
    ⟨1,one_ne_zero,fun _ _ => trivial⟩
  obtain ⟨X,k,g⟩ := lists n d h
  exact regular_lower (diagonal d) X k (fun i => (g i).1)
    (fun i => regular_of_surj (LinearMap.surjective_of_injective (g i).2))

theorem five : 112384 ≤ edDegree 5 := lower 5
theorem six : 1235456 ≤ edDegree 6 := lower 6

end SP03.Quartet
