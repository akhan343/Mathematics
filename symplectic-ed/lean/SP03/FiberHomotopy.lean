module
public import SP03.FiberKoszul

/-! Contraction by the equation vector is null-homotopic after multiplying by an element of its ideal. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge.Plane
namespace Pole
namespace Koszul
variable {ι R : Type} [CommRing R] {T B : List ι → R}


variable [Fintype ι] {g : ι → R} {J : Ideal R} {p : R}

theorem wedge_sum (a g : ι → R) (X : ι → List ι → R) (l : List ι) :
    (∑ i, g i*wedge a (X i) l) = wedge a (fun v => ∑ i, g i*X i v) l := by
  induction l generalizing X with
  | nil => simp [wedge]
  | cons j l ih =>
    simp only [wedge,mul_sub,Finset.sum_sub_distrib]
    rw [ih (fun i => tail j (X i)),Finset.mul_sum]
    exact congrArg (fun v => v - wedge a (fun s => ∑ i, g i * X i (j::s)) l)
      (Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _)

theorem contract_wedge (a g : ι → R) (T : List ι → R) (l : List ι) :
    down g (wedge a T) l = (∑ i,g i*a i)*T l - wedge a (down g T) l := by
  simp only [down,wedge,mul_sub,Finset.sum_sub_distrib]
  rw [wedge_sum a g (fun i => tail i T),Finset.sum_mul]
  simp only [tail,mul_assoc]
  rfl

omit [Fintype ι] in
theorem wedge_ideal (a : ι → R) (l : List ι) (z : ∀ s : List ι, s.length+1=l.length → T s∈J) :
    wedge a T l ∈ J := by
  induction l generalizing T with
  | nil => exact J.zero_mem
  | cons i l ih =>
    rw [wedge]
    exact J.sub_mem (J.mul_mem_left _ (z _ rfl)) (ih (fun s v => z (i::s) (by simp [v])))

omit [Fintype ι] in
theorem odd_divide (t : Alt T) (c : R) (e : c+c=1) (p : R) (J : Ideal R) :
    ∃ B, Alt B ∧ ∀ l, (∃ y, T l-p*y∈J) → T l-p*B l∈J := by
  classical
  have aux (x : R) : ∃ y, (∃ z,x-p*z∈J) → x-p*y∈J := by
    by_cases h : ∃ z,x-p*z∈J
    · obtain ⟨y,w⟩ := h; exact ⟨y,fun _ => w⟩
    exact ⟨0,fun g => (h g).elim⟩
  choose f a using aux
  refine ⟨fun l => c*(f (T l)-f (-T l)),fun u i j v => ?_,fun l h => ?_⟩
  · dsimp only
    rw [t u i j v,neg_neg]
    ring
  have n : ∃ y,-T l-p*y∈J := by
    obtain ⟨z,b⟩ := h
    refine ⟨-z,?_⟩
    simpa only [mul_neg,neg_sub,neg_sub_neg] using J.neg_mem b
  have v := J.mul_mem_left c (J.sub_mem (a _ h) (a _ n))
  convert v using 1
  linear_combination -T l*e

end Koszul

end Pole

end SP03.Series.Gauge.Plane
end

