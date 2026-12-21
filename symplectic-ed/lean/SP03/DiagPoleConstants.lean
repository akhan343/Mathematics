module
public import SP03.DiagPoleGeneric

/-! Transport of the frames and the coefficient formulas to the Hahn field. -/
@[expose] public section
noncomputable section
namespace SP03.Series.DiagPole
open Matrix Gauge.Plane.Pole
set_option maxHeartbeats 2500000

abbrev cst := (HahnSeries.C : ℂ →+* F)
abbrev put := cst.mapMatrix (m:=I)
abbrev put4 := cst.mapMatrix (m:=Fin 4)
abbrev ei := cst e

theorem ei_sq : ei^2 = -1 := by rw [ei,← map_pow,e2,map_neg,map_one]
theorem put_tr (A : M ℂ) : put Aᵀ = (put A)ᵀ := rfl
theorem put_std : put (std 4 ℂ) = std 4 F := (std_const 4).symm
theorem put_dbl (A B : Bl ℂ) : put (double A B) = double (put4 A) (put4 B) := by
  change (fromBlocks A 0 0 B).map cst=_
  rw [fromBlocks_map,Matrix.map_zero cst (map_zero cst)]; rfl

theorem put_J : put (J ℂ) = J F := by
  have t : put4 form = form := by
    ext i k : 1
    fin_cases i <;> fin_cases k <;> simp [put4,form]
  rw [J,put_dbl,t]
theorem put_G : put (G ℂ) = G F := by
  have t : put4 gram = gram := by
    ext i k : 1
    fin_cases i <;> fin_cases k <;> simp [put4,gram]
  rw [G,put_dbl,t]
theorem put_H : put (H e) = H ei := by
  have t : put4 (h e) = h ei := by
    ext i k : 1
    by_cases u : i=k
    · subst k; fin_cases i <;> simp [put4,h,ei]
    simp [put4,h,u]
  rw [H,put_dbl,t]

theorem put_back (A : M ℂ) : put (back A) = back (put A) := by
  rw [back,map_mul,map_mul,map_neg,put_J,put_std,put_tr]; rfl

theorem Frame.put_frame {L R : M ℂ} (a : Frame L R e) : Frame (put L) (put R) ei := by
  constructor
  · rw [← put_std,← put_tr,← map_mul,← map_mul,a.left,put_J]
  · rw [← put_std,← put_tr,← map_mul,← map_mul,a.right,put_J]
  · rw [← put_tr,← map_mul,a.metric,put_G]
  rw [← put_std,← put_H,← map_mul,← map_mul,a.eig]

namespace Plan
def lift (x : Plan ℂ) : Plan F :=
  ⟨cst x.u,cst x.b,cst x.c,cst x.n,cst x.s,cst x.z,cst x.o,cst x.p,cst x.q⟩

theorem put_finite (x : Plan ℂ) :
    put4 (x.finitePart e) = x.lift.finitePart ei := by
  ext i k : 1
  unfold put4 lift ei
  generalize cst = φ
  fin_cases i <;> fin_cases k <;> simp [finitePart, map_ofNat]
theorem put_quad (x : Plan ℂ) :
    put4 (x.quad e) = x.lift.quad ei := by
  ext i k : 1
  unfold put4 lift ei
  generalize cst = φ
  fin_cases i <;> fin_cases k <;> simp [quad]
  ring
theorem put_lin (x y : Plan ℂ) :
    put4 (x.lin y e) = x.lift.lin y.lift ei := by
  ext i k : 1
  unfold put4 lift ei
  generalize cst = φ
  fin_cases i <;> fin_cases k <;> simp [lin]
  ring
theorem put_linearPart (x y : Plan ℂ) :
    put (x.linearPart y e) = x.lift.linearPart y.lift ei := by
  have t (A B : Bl ℂ) : put (fromBlocks 0 A B 0) = fromBlocks 0 (put4 A) (put4 B) 0 := by
    change (fromBlocks 0 A B 0).map cst=_
    rw [fromBlocks_map,Matrix.map_zero cst (map_zero cst)]; rfl
  rw [linearPart,t,map_neg,put_lin,put_lin]; rfl
end Plan

end SP03.Series.DiagPole
end
