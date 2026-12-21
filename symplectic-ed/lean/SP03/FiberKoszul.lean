module
public import SP03.FiberLength

/-! Alternating arrays on words. Only commutative-ring arithmetic is used. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge.Plane
namespace Pole
namespace Koszul
variable {ι R : Type} [CommRing R] {T B : List ι → R}


def Alt (T : List ι → R) :=
  ∀ (u : List ι) (i j : ι) (v : List ι), T (u ++ i::j::v) = -T (u ++ j::i::v)
def tail (i : ι) (T : List ι → R) := fun l => T (i::l)
def wedge (a : ι → R) (T : List ι → R) : List ι → R
  | [] => 0
  | i::l => a i*T l - wedge a (tail i T) l

theorem Alt.prepend (t : Alt T) (i : ι) : Alt (Koszul.tail i T) :=
  fun u j k v => t (i::u) j k v

theorem wedge_neg (a : ι → R) (l : List ι) :
    wedge a (fun w => - T w) l= -wedge a T l := by
  induction l generalizing T with
  | nil => simp [wedge]
  | cons i l ih =>
    rw [wedge,wedge,show tail i (fun w => - T w) = (fun w => - tail i T w) from rfl,ih]
    ring

theorem Alt.wedge (t : Alt T) (a : ι → R) : Alt (Koszul.wedge a T) := by
  intro u
  induction u generalizing T with
  | nil =>
    intro i j v
    have e : tail j (tail i T) = fun w => -tail i (tail j T) w := funext fun w => t [] i j w
    simp only [List.nil_append,Koszul.wedge,e,wedge_neg]
    simp only [tail]
    ring
  | cons k u ih =>
    intro i j v
    simp only [List.cons_append,Koszul.wedge,t u i j v,ih (t.prepend k) i j v]
    ring

theorem Alt.dup (t : Alt T) (l : List ι) (h : ¬l.Nodup)
    (c : R) (e : c+c=1) : T l=0 := by
  induction l generalizing T with
  | nil => simp at h
  | cons i l ih =>
    by_cases b : i∈l
    · obtain ⟨s,v,rfl⟩ := List.append_of_mem b
      clear h b ih
      induction s generalizing T with
      | nil =>
        have w : T (i::i::v)= -T (i::i::v) := t [] i i v
        calc
          _ = (c+c)*T (i::i::v) := by rw [e,one_mul]; rfl
          _ = 0 := by rw [add_mul,← mul_add,eq_neg_iff_add_eq_zero.mp w,mul_zero]
      | cons j s f =>
        rw [List.cons_append]
        have w := t [] i j (s ++ i::v)
        rw [List.nil_append,List.nil_append] at w
        rw [w,show T (j::i::(s ++ i::v))=0 from f (t.prepend j),neg_zero]
    exact ih (t.prepend i) (fun k => h (List.nodup_cons.mpr ⟨b,k⟩))

variable [Fintype ι] {g : ι → R}
def down (g : ι → R) (T : List ι → R) (l : List ι) := ∑ i, g i*T (i::l)

theorem Alt.contract (t : Alt T) (g : ι → R) : Alt (Koszul.down g T) := by
  intro u i j v
  rw [Koszul.down,Koszul.down,← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun k _ => by
    have h := t (k::u) i j v
    simp only [List.cons_append] at h
    rw [h,mul_neg]

theorem Alt.square (t : Alt T) (g : ι → R) (c : R) (e : c+c=1) (l : List ι) :
    down g (down g T) l=0 := by
  have h : down g (down g T) l= -down g (down g T) l := by
    simp only [down,Finset.mul_sum]
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [show T (i::j::l)= -T (j::i::l) from t [] _ _ _]
    ring
  have v := eq_neg_iff_add_eq_zero.mp h
  calc
    _ = (c+c)*down g (down g T) l := by rw [e,one_mul]
    _ = 0 := by rw [add_mul,← mul_add,v,mul_zero]

end Koszul

end Pole

end SP03.Series.Gauge.Plane
end

