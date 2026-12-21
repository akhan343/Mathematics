module
public import SP03.ThinMinor

/-! Three local sums for an alleged direction at infinity. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge.Plane.Pole.Thin
open Matrix Pencil
variable {m : ℕ} {d : Idx m → ℂ} {Y : ComplexMat m}
variable {i j k l : Fin m}


def gap (Y : ComplexMat m) (i j : Fin m) :=
  Y (.inl i) (.inl j)^2+Y (.inl i) (.inr j)^2-
    (Y (.inr i) (.inl j)^2+Y (.inr i) (.inr j)^2)
def dot (Y : ComplexMat m) (i j : Fin m) :=
  Y (.inl i) (.inl j)*Y (.inr i) (.inl j)+Y (.inl i) (.inr j)*Y (.inr i) (.inr j)
def area (Y : ComplexMat m) (i j : Fin m) :=
  Y (.inl i) (.inl j)*Y (.inr i) (.inr j)-Y (.inl i) (.inr j)*Y (.inr i) (.inl j)

theorem total_gap (g : Direction d Y) (i : Fin m) : ∑ j, gap Y i j=0 := by
  have h := (row_pair g rfl (.inl i)).2
  simpa [gap,sq,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    Matrix.mul_apply,Fintype.sum_sum_type,sub_eq_zero] using h.symm
theorem total_dot (g : Direction d Y) (i : Fin m) : ∑ j, dot Y i j=0 := by
  have h := (row_pair g rfl (.inl i)).1
  simpa [dot,Finset.sum_add_distrib,Matrix.mul_apply,Fintype.sum_sum_type] using h
theorem total_area (g : Direction d Y) (i : Fin m) : ∑ j, area Y i j=0 := by
  simpa [area,mul_comm] using wedge_sum g.flip (.inl i) (.inr i)

def moment (Y : ComplexMat m) (i j : Fin m) : Vec ℂ :=
  (gap Y i j,gap Yᵀ i j,area Yᵀ i j)

theorem total_moment (g : Direction d Y) (i : Fin m) : ∑ j, moment Y i j=0 := by
  ext <;> simp [Prod.fst_sum,Prod.snd_sum,moment,total_gap g,total_gap g.flip,total_area g.flip]

theorem not_edge (z : ¬Edge Y i j) (s t : Bool) : Y (signIndex i s) (signIndex j t)=0 :=
  by_contra fun v => z ⟨s,_,(hh j t).1,v⟩
theorem off (z : ¬Edge Y i j) :
    gap Y i j=0 ∧ area Y i j=0 ∧ dot Y i j=0 := by
  have t := not_edge z
  simp only [gap,area,dot,show Y (.inl i) (.inl j)=0 from t true true,
    show Y (.inl i) (.inr j)=0 from t true false,
    show Y (.inr i) (.inl j)=0 from t false true,
    show Y (.inr i) (.inr j)=0 from t false false]
  norm_num

theorem three_sum {A : Type} [AddCommMonoid A] {f : Fin m → A}
    (h : Distinct i j k l) (e : ∑ j, f j=0) (z : ∀ t, t≠j → t≠k → t≠l → f t=0) :
    f j+f k+f l=0 := by
  have r : ∑ t ∈ ({j,k,l} : Finset _), f t=0 := by
    rw [← e]
    apply Finset.sum_subset (Finset.subset_univ _)
    intro t _ a
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at a
    exact z _ a.1 a.2.1 a.2.2
  simpa [h.jk,h.jl,h.kl,add_assoc] using r

end SP03.Series.Gauge.Plane.Pole.Thin
