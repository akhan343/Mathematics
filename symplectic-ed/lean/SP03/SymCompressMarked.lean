module
public import SP03.SymCompressOrbit

/-! The eleven invariant coordinates and the remaining twenty-one coordinates
of the marked chart. The sign checks depend only on the linear section. -/
@[expose] public section
noncomputable section
namespace SP03.SymmetricCut.Compressed.Marked
open Matrix Series Series.Gauge.Plane Series.Gauge.Plane.Pole
open PrimeFiber PrimeLift Compress MvPolynomial Module Place
open _root_.SP03.SymmetricCut.Compressed.Pencil

set_option maxHeartbeats 2000000
variable {K : Type} [Field K] {z : Label → K} (c : Chart (data z)) (two : IsUnit (2:K))

def anchor (i : Fin 11) : Reduced 4 :=
  ⟨if i.val < 8 then i.val else 8 + 8*(i.val-8),by split <;> omega⟩

def moving (a : Fin 21) : Reduced 4 := ⟨9+a.val+a.val/7,by omega⟩

theorem partition : ∀ r : Reduced 4, (∃ i, anchor i = r) ∨ (∃ a, moving a = r) := by
  decide +kernel

def fixedVars (i : Fin 11) := letter (Residue.read c) (anchor i)
def movingVars (a : Fin 21) := letter (Residue.read c) (moving a)

def ix (k : ℕ) : I :=
  if k < 4 then .inl ⟨k%4,by omega⟩ else .inr ⟨k%4,by omega⟩

def left (r : Reduced 4) : I :=
  if r.val < 8 then ix r.val
  else ix (#[0,0,0,1,1,2].getD ((r.val-8)/4) 0)

def right (r : Reduced 4) : I :=
  if r.val < 8 then ix r.val
  else ix (#[1,2,3,2,3,3].getD ((r.val-8)/4) 0 + 4*(r.val/2%2))

def bit (i : I) := decide (_root_.SP03.Pencil.halfIdx i = 2)
def sign (r : Reduced 4) := bit (left r) ^^ bit (right r)

def selector (K : Type) [Field K] (r : Reduced 4) : Place.polys K :=
  let u := X (left r,right r)
  let v := X (right r,left r)
  if r.val < 8 then u else if r.val%2=0 then u+v else u-v

def sectionOK : Prop :=
  ∀ r, letter (Residue.read c) r = cls (data z) (selector K r)

theorem sigma_X (i j : I) :
    Place.flip (firstSign K) (X (i,j)) =
      if (bit i ^^ bit j) then -X (i,j) else X (i,j) := by
  rw [Place.flip,aeval_X]
  unfold bit firstSign
  by_cases hi : _root_.SP03.Pencil.halfIdx i = 2 <;>
    by_cases hj : _root_.SP03.Pencil.halfIdx j = 2 <;> simp [hi,hj]

theorem sign_rule (sec : sectionOK c) (r : Reduced 4) :
    Residue.sigma z (letter (Residue.read c) r) =
      if sign r then -letter (Residue.read c) r else letter (Residue.read c) r := by
  rw [sec]
  change cls (data z) (Place.flip (firstSign K) (selector K r)) = _
  unfold selector
  simp only [apply_ite (Place.flip (firstSign K)),map_add,map_sub,sigma_X]
  rw [Bool.xor_comm (bit (right r)),← sign]
  cases h : sign r <;> split_ifs <;> simp_all <;> abel

theorem sign_anchor : ∀ i, sign (anchor i) = false := by decide +kernel

theorem mirror_X {i j : I} (s : i.isLeft = j.isLeft) :
    Place.flip (Triple.parity K) (X (i,j)) = X (i,j) := by
  rw [Place.flip,aeval_X]
  cases i <;> cases j <;> simp_all [Triple.parity]

theorem anchor_ok (sec : sectionOK c) (i : Fin 11) : Residue.fixed z two (fixedVars c i) := by
  have m : ∀ i, (left (anchor i)).isLeft = (right (anchor i)).isLeft := by decide +kernel
  have d : ∀ i, (anchor i).val < 8 → left (anchor i) = right (anchor i) := by decide +kernel
  have e : ∀ i, ¬ (anchor i).val < 8 → (anchor i).val%2 = 0 := by decide +kernel
  unfold fixedVars
  refine ⟨by rw [sign_rule c sec,sign_anchor]; rfl,?_,?_⟩
  · rw [sec]
    change cls (data z) (Place.tr K (selector K (anchor i))) = _
    unfold selector
    dsimp only
    by_cases h : (anchor i).val < 8
    · rw [ite_eq_left h,d i h,Place.tr,aeval_X]
    rw [ite_eq_right h,ite_eq_left (e i h),map_add,Place.tr,aeval_X,aeval_X,add_comm]
  rw [sec]
  change cls (data z) (Place.flip (Triple.parity K) (selector K (anchor i))) = _
  unfold selector
  simp only [apply_ite (Place.flip (Triple.parity K)),map_add,map_sub,
    mirror_X (m i),mirror_X (m i).symm]

theorem moving_test (sec : sectionOK c)
    (cub : ∀ a b d, (sign (moving a) ^^ sign (moving b) ^^ sign (moving d)) = true →
      movingVars c a * movingVars c b * movingVars c d ∈ step (fixedVars c) (F (Residue.read c) 2)) :
    LinearMap.range (Residue.P z two) ≤ hull (fixedVars c) (Residue.sector c two 5) := by
  apply Residue.generated_five c two (anchor_ok c two sec) (sign_rule c sec)
  have move (r : Reduced 4) (h : letter (Residue.read c) r ∉ Set.range (fixedVars c)) :
      ∃ a, moving a = r := by
    rcases partition r with ⟨i,rfl⟩|k
    · exact (h ⟨i,rfl⟩).elim
    exact k
  intro i j k hi hj hk t
  obtain ⟨a,rfl⟩ := move i hi
  obtain ⟨b,rfl⟩ := move j hj
  obtain ⟨d,rfl⟩ := move k hk
  exact cub a b d t

#print axioms sign_rule
#print axioms anchor_ok
#print axioms moving_test

end SP03.SymmetricCut.Compressed.Marked
end
