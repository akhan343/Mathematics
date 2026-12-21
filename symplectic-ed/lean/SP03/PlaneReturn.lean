module
public import SP03.PlaneLocal

/-! Return to the moving frames from a nearby central matrix, with no spectral assumptions. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge.Plane
open Matrix


open Filter Topology
variable {m : ℕ} {U X Y : ComplexMat m} {A B E F : Frame m ℂ} {x : State m ℂ}


def codePair (V : Frame m ℂ) (S : Sq 2 ℂ) : Pair ℂ :=
  ![(Vᵀ*V) 0 0,(Vᵀ*V) 1 1,(Vᵀ*V) 0 1,S 0 1]
def adjointFrame (B : Frame m ℂ) := B*(Bᵀ*B)⁻¹
def back (E : Frame m ℂ) (U X : ComplexMat m) (A B : Frame m ℂ) : State m ℂ :=
  put (codePair B (mult E ((U-X)*B)))
    (codePair A (mult (adjointFrame B) ((U-X)ᵀ*A))) A B

theorem adj_left (t : (Bᵀ*B).det≠0) : (adjointFrame B)ᵀ * B=1 := by
  apply back_pair
  rw [adjointFrame,← Matrix.mul_assoc,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr t)]

theorem code_value (V : Frame m ℂ) {S : Sq 2 ℂ} (s : Sᵀ = -S)
    (v : Vᵀ*std m ℂ*V=0) :
    Vᵀ*V=symm (codePair V S) ∧ anti (codePair V S)=S ∧
      bal V V-take3 (codePair V S)=0 := by
  have a (i j) : S j i = -S i j := congrArg (fun M => M i j) s
  have b (i) : S i i = 0 := add_self_eq_zero.mp (eq_neg_iff_add_eq_zero.mp (a i i))
  have c : (Vᵀ*V) 1 0=(Vᵀ*V) 0 1 := congrArg (fun M => M 0 1)
    (show (Vᵀ*V)ᵀ=Vᵀ*V by rw [transpose_mul,transpose_transpose])
  rw [Matrix.mul_assoc,Slice.Four.stdJ] at v
  refine ⟨?_,?_,sub_eq_zero.mpr ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [symm,codePair,c]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [anti,codePair,b,a 0 1]
  · funext i; fin_cases i <;> simp [bal,take3,codePair,v]

theorem back_eq (c : central U X) (p : X=A*Bᵀ) (v : Eᵀ*A=1)
    (b : (Bᵀ*B).det≠0) : eq E U (back E U X A B)=0 := by
  have t := incident_iff.mp c
  have za : skew ((U-X)*B*Aᵀ*std m ℂ) := by
    simpa only [p,transpose_mul,transpose_transpose,Matrix.mul_assoc] using t.2.2
  have zb : skew ((U-X)ᵀ*A*Bᵀ*std m ℂ) := by
    simpa only [p,Matrix.mul_assoc] using t.1.2
  have l := adj_left b
  obtain ⟨s,y⟩ := recover v za
  obtain ⟨d,w⟩ := recover l zb
  have ai := (frame_of_factor ⟨_,v⟩ l (by rw [← p]; exact c.1.1)).1
  have bi := (frame_of_factor ⟨_,l⟩ v (by
    simpa only [p,transpose_mul,transpose_transpose] using c.2.1)).1
  obtain ⟨k,r,h⟩ := code_value B s bi
  obtain ⟨j,u,g⟩ := code_value A d ai
  rw [← r] at y
  rw [← u] at w
  obtain ⟨e,f⟩ := (laws v k j p).mpr ⟨y,w⟩
  rw [Matrix.mul_assoc E,Slice.Four.stdJ] at e
  rw [Slice.Four.stdJ] at f
  exact put_zero.mpr ⟨h,g,sub_eq_zero.mpr e,f⟩

theorem back_self (w : Witness E U x) :
    back E U (Z x) (fstA x) (sndB x)=x := by
  have h := put_zero.mp w.simple.1
  have n := (normals w.simple.1 w.detA).1
  have k := (balances h.1).1
  have l := (balances h.2.1).1
  have u : fstA x*symm (left x)+std m ℂ*fstA x*anti (left x)+E*Eᵀ*fstA x-U*sndB x=E := by
    rw [Slice.Four.stdJ,Matrix.mul_assoc E]
    exact sub_eq_zero.mp h.2.2.1
  have v : sndB x*symm (right x)+std m ℂ*sndB x*anti (right x)-Uᵀ*fstA x=0 := by
    rw [Slice.Four.stdJ]
    exact h.2.2.2
  obtain ⟨a,b⟩ := (laws n k l (Z:=Z x) rfl).mp ⟨u,v⟩
  rw [back,a,b,extract n,extract (adj_left w.detB)]
  have cp (V : Frame m ℂ) (q : Pair ℂ) (z : Vᵀ*V=symm q) : codePair V (anti q)=q := by
    funext i; fin_cases i <;> simp [codePair,z,symm,anti]
  rw [cp _ _ k,cp _ _ l,unpack]

end SP03.Series.Gauge.Plane
end

