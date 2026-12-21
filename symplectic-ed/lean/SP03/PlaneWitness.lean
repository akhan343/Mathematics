module
public import SP03.PlaneLift
public import SP03.PlaneSplit
public import SP03.PlaneResidue

/-! A regular frame chart gives a genuine rank-two central matrix. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge.Plane
open Matrix
variable {m : ℕ} {R S : Type} [CommRing R] [CommRing S]


open Slice.Four

structure Witness (E : Frame m R) (U : Mat m R) (x : State m R) : Prop where
  simple : Simple E U x
  detA : (Eᵀ*fstA x).det ≠ 0
  detB : ((sndB x)ᵀ*sndB x).det ≠ 0

variable {E : Frame m R} {U : Mat m R} {x : State m R}
theorem gram_map (g : R →+* S) (A B : Frame m R) :
    g (Aᵀ*B).det=((A.map g)ᵀ*B.map g).det := by
  rw [RingHom.map_det,RingHom.mapMatrix_apply,Matrix.map_mul,Matrix.transpose_map]

theorem Witness.map (w : Witness E U x) (g : R →+* S) (i : Function.Injective g) :
    Witness (E.map g) (U.map g) (g ∘ x) := by
  refine ⟨w.simple.map g i,?_,?_⟩
  · have t := (map_ne_zero_iff g i).mpr w.detA
    rw [gram_map] at t; exact t
  · have t := (map_ne_zero_iff g i).mpr w.detB
    rw [gram_map] at t; exact t

section
variable {E : Frame m ℂ} {U : ComplexMat m} {x : State m ℂ}
theorem balances {A : Frame m ℂ} {q : Pair ℂ} (b : bal A A-take3 q=0) :
    Aᵀ*A=symm q ∧ Aᵀ*std m ℂ*A=0 := by
  replace b := sub_eq_zero.mp b
  have c₀ : (Aᵀ*A) 0 0=q 0 := congrFun b 0
  have c₁ : (Aᵀ*A) 1 1=q 1 := congrFun b 1
  have c₂ : (Aᵀ*A) 0 1=q 2 := congrFun b 2
  have c₃ : (Aᵀ*(J m ℂ*A)) 0 1=0 := congrFun b 3
  have a : (Aᵀ*A)ᵀ=Aᵀ*A := by rw [transpose_mul,transpose_transpose]
  have t : (Aᵀ*A) 1 0=q 2 := (congrArg (fun M => M 0 1) a).trans c₂
  constructor
  · ext i j; fin_cases i <;> fin_cases j <;> simp [symm,c₀,c₁,c₂,t]
  · apply Slice.iso_upper (a:=(2:ℂ)⁻¹) (by norm_num) std_transpose
    intro i j e
    fin_cases i <;> fin_cases j <;> first | exact absurd e (by decide) |
      rw [Matrix.mul_assoc,stdJ]; exact c₃

theorem normals (w : eq E U x=0) (c : (Eᵀ*fstA x).det≠0) :
    Eᵀ*fstA x=1 ∧ central U (Z x) := by
  have e := put_zero.mp w
  obtain ⟨k,b⟩ := balances e.1
  obtain ⟨l,a⟩ := balances e.2.1
  have s (p : Pair ℂ) : (anti p)ᵀ = -anti p := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [anti]
  have p : fstA x*symm (left x)+std m ℂ*fstA x*anti (left x)+E*Eᵀ*fstA x-U*sndB x=E := by
    rw [stdJ,Matrix.mul_assoc E]
    exact sub_eq_zero.mp e.2.2.1
  have q : sndB x*symm (right x)+std m ℂ*sndB x*anti (right x)-Uᵀ*fstA x=0 := by
    rw [stdJ]
    exact e.2.2.2
  have h := normalize (isUnit_iff_ne_zero.mpr c) k l a b p q
  obtain ⟨u,v⟩ := (laws h k l (Z:=Z x) rfl).mp ⟨p,q⟩
  exact ⟨h,central_of rfl a b (s _) (s _) u v⟩

theorem root_centre (w : eq E U x=0) (c : (Eᵀ*fstA x).det≠0)
    (l : ((sndB x)ᵀ*sndB x).det≠0) : central U (Z x) ∧ (Z x).rank=2 := by
  obtain ⟨e,t⟩ := normals w c
  refine ⟨t,le_antisymm ?_ ?_⟩
  · exact (rank_mul_le_left _ _).trans (by simpa using rank_le_card_width (fstA x))
  · have b := (rank_mul_le_left (Eᵀ*Z x) (sndB x)).trans (rank_mul_le_right _ _)
    rwa [Z,← Matrix.mul_assoc,e,Matrix.one_mul,rank_of_det_ne_zero l,
      Fintype.card_fin,← show Z x = fstA x*(sndB x)ᵀ from rfl] at b

theorem Witness.centre (w : Witness E U x) : central U (Z x) ∧ (Z x).rank=2 :=
  root_centre w.simple.1 w.detA w.detB

def Present (x : State m ℂ) (i : Fin m) := ∃ b : Bool, ∃ j, fstA x (signIndex i b) j ≠ 0
def Hits (X : ComplexMat m) (i : Fin m) := ∃ b : Bool, ∃ j, X (signIndex i b) j ≠ 0

theorem Witness.rows (w : Witness E U x) (i : Fin m) : Hits (Z x) i ↔ Present x i := by
  constructor
  · rintro ⟨b,j,t⟩
    refine ⟨b,?_⟩
    by_contra! z
    exact t (by simp [Z,Matrix.mul_apply,z])
  · rintro ⟨b,j,t⟩
    refine ⟨b,?_⟩
    by_contra! z
    have h : Z x * (sndB x*((sndB x)ᵀ*sndB x)⁻¹) = fstA x := by
      rw [Z,Matrix.mul_assoc,← Matrix.mul_assoc (sndB x)ᵀ,
        mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr w.detB),Matrix.mul_one]
    apply t
    rw [← h]
    simp [Matrix.mul_apply,z]
end

end SP03.Series.Gauge.Plane
end

