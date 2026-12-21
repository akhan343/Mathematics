module
public import SP03.PlaneCommute

/-! Polynomial compatibility survives passage to the lowest Hahn coefficient. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge.Plane
open Matrix


namespace Pole
variable {m : ℕ} {f : Series.F ≃+* ℂ} {U Z V : Mat m Series.F} {p q : ℚ}

variable {X Y D R : ComplexMat m} {A B E H : Frame m ℂ} {d : Idx m → ℂ}

theorem series_compatible (h : central (f.mapMatrix U) (f.mapMatrix Z))
    (t : (f.mapMatrix Z).rank=2) (r : Rᵀ= -R) :
    proportionalRows (torsion U Z) (turn (Z*datum R*Zᵀ)) := by
  have s : f.mapMatrix (std m F)=std m ℂ := by
    ext i j
    rcases i with i|i <;> rcases j with j|j <;>
      simp [std_blocks,Matrix.one_apply,apply_ite f]
  have b (T : Mat m F) : f.mapMatrix Tᵀ=(f.mapMatrix T)ᵀ := rfl
  have o : (datum R)ᵀ= -datum R := by
    rw [show (datum R)ᵀ=datum Rᵀ from rfl,r]
    ext i j : 1
    exact map_neg HahnSeries.C _
  have y := compatible h t (R:=f.mapMatrix (datum R)) (by rw [← b,o,map_neg])
  have w : f.mapMatrix (torsion U Z)=torsion (f.mapMatrix U) (f.mapMatrix Z) := by
    simp only [torsion,map_sub,map_mul,b]
  have v : f.mapMatrix (turn (Z*datum R*Zᵀ))=
      turn (f.mapMatrix Z*f.mapMatrix (datum R)*(f.mapMatrix Z)ᵀ) := by
    simp only [turn,map_sub,map_mul,s,b]
  rw [← w,← v] at y
  intro i j k l
  apply f.injective
  rw [map_mul,map_mul]
  exact y i j k l

theorem highest (h : proportionalRows Z V) (l : low q Z) (s : low p V) :
    proportionalRows (Series.part q Z) (Series.part p V) := by
  intro i j k u
  have w := congrArg (fun x : F => x.coeff (q+p)) (h i j k u)
  rw [coeff_product (l i j) (s k u) le_rfl,coeff_product (l k u) (s i j) le_rfl,
    ite_eq_left rfl,ite_eq_left rfl] at w
  exact w

def Fits (D Y : ComplexMat m) :=
  ∀ R : ComplexMat m, Rᵀ= -R → proportionalRows (torsion D Y) (turn (Y*R*Yᵀ))

theorem fits_initial (h : central (f.mapMatrix U) (f.mapMatrix Z))
    (t : (f.mapMatrix Z).rank=2) (b : over D U) (l : low q Z) :
    Fits D (Series.part q Z) := by
  intro R r
  have y := series_compatible h t r
  have v := (l.right (datum_low R)).mul l.tr
  have w := highest y ((b.1.left l.tr).sub (l.right b.1.tr)) ((jlow.left v).sub (v.right jlow))
  rw [torsion,turn,part_sub,left_part b.1 l.tr,right_part l b.1.tr,part_transpose,part_transpose,b.2,
    part_sub,left_part jlow v,right_part v jlow,jpart,
    part_mul (l.right (datum_low R)) l.tr,right_part l (datum_low R),part_data,part_transpose] at w
  exact w

theorem scale_of_rows (h : proportionalRows X Y) (e : Y≠0) :
    ∃ s : ℂ, X=s • Y := by
  obtain ⟨i,j,v⟩ : ∃ i j, Y i j≠0 := by
    by_contra! k
    exact e (Matrix.ext k)
  refine ⟨X i j/Y i j,?_⟩
  ext k l
  rw [Matrix.smul_apply,smul_eq_mul,div_mul_eq_mul_div,eq_div_iff v,h]

theorem coefficient (a : AlgebraicIndependent ℚ d) (g : Direction d Y)
    (r : Y.rank≤2) (t : Fits (diagonal d) Y) (p : Y=A*Bᵀ) (b : Hᵀ*B=1) :
    ∃ s : ℂ, torsion (diagonal d) Y=s • turn (minorForm A) := by
  apply scale_of_rows _ (independent_minor a g r p)
  let R := H*cross*Hᵀ
  have u : Rᵀ= -R := by simp [R,cross_t,Matrix.mul_assoc]
  have c : Y*R*Yᵀ=minorForm A := by
    rw [show R=_ from rfl,← Matrix.mul_assoc,← Matrix.mul_assoc,
      show Y*H=A by rw [p,Matrix.mul_assoc,back_pair b,Matrix.mul_one],
      Matrix.mul_assoc,← transpose_mul,show Y*H=A by rw [p,Matrix.mul_assoc,back_pair b,Matrix.mul_one]]
    rfl
  exact c ▸ t R u

end Pole

end SP03.Series.Gauge.Plane
end

