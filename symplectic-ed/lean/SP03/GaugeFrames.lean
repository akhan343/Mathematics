module
public import SP03.CornerRank

/-! Canonical frames and skew multipliers on a nonzero corner. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge
open Matrix
variable {m r : ℕ} {R : Type} [CommRing R]

abbrev Sq (r : ℕ) (R : Type) := Matrix (Fin r) (Fin r) R
abbrev Tall (m r : ℕ) (R : Type) := Matrix (Idx m) (Fin r) R
def incl (h : r ≤ m) (R : Type) [CommRing R] : Tall m r R :=
  of fun i j => if i = north h j then 1 else 0

theorem orth (h : r ≤ m) : (incl h R)ᵀ * incl h R = 1 := by
  ext i j
  simp [incl,Matrix.mul_apply,Function.swap,eq_comm,(north h).injective.eq_iff,Matrix.one_apply]

theorem block (h : r ≤ m) (Z : Mat m R) :
    (incl h R)ᵀ * Z * incl h R = Z.submatrix (north h) (north h) := by
  ext i j
  simp [incl,Matrix.mul_apply]

theorem projection (h : r ≤ m) : incl h ℂ * (incl h ℂ)ᵀ = reference h ℂ := by
  classical
  ext i j
  simp only [incl,Matrix.mul_apply,of_apply,transpose_apply,reference,diagonal_apply]
  by_cases p : i ∈ Set.range (north h)
  · obtain ⟨k,rfl⟩ := p
    rw [Finset.sum_eq_single k]
    · simp [eq_comm]
    · intro l _ n
      simp [(north h).injective.eq_iff,Ne.symm n]
    · simp
  · have a (k) : i ≠ north h k := fun e => p ⟨_,e.symm⟩
    simp [a,p]

variable {U Z : ComplexMat m} {A B E Y : Thin m r}

def first (E : Thin m r) (Z : ComplexMat m) := Z*E*(Eᵀ*Z*E)⁻¹
def second (E : Thin m r) (Z : ComplexMat m) := Zᵀ*E

structure Chart (E : Thin m r) (Z : ComplexMat m) (A B : Thin m r) : Prop where
  prod : Z = A * Bᵀ
  norm : Eᵀ * A = 1
  reg : IsUnit (Bᵀ * E).det

theorem Chart.corner (x : Chart E Z A B) : Eᵀ*Z*E = Bᵀ*E := by
  rw [x.prod,← Matrix.mul_assoc,x.norm,Matrix.one_mul]

theorem Chart.left (x : Chart E Z A B) : first E Z = A := by
  rw [first,x.corner,x.prod,Matrix.mul_assoc A Bᵀ,Matrix.mul_assoc A,mul_nonsing_inv _ x.reg,Matrix.mul_one]

theorem Chart.right (x : Chart E Z A B) : second E Z = B := by
  rw [second,x.prod,transpose_mul,transpose_transpose,Matrix.mul_assoc,back_pair x.norm,Matrix.mul_one]

theorem chart (e : Z.rank=r) (q : IsUnit (Eᵀ*Z*E).det) :
    Chart E Z (first E Z) (second E Z) := by
  constructor
  · obtain ⟨F,G,_,_,p,_,_⟩ := thin_factor Z e
    let C := Eᵀ*Z*E
    have b : Gᵀ*E*C⁻¹*(Eᵀ*F)=1 := by
      apply mul_eq_one_comm.mp
      rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc Eᵀ,
        ← p,mul_nonsing_inv _ q]
    calc
      Z = F * (Gᵀ*E*C⁻¹*(Eᵀ*F)) * Gᵀ := by rw [b,Matrix.mul_one,← p]
      _ = first E Z * (second E Z)ᵀ := by
        unfold C first second
        rw [p]
        simp only [transpose_mul,transpose_transpose,Matrix.mul_assoc]
  · rw [first,← Matrix.mul_assoc,← Matrix.mul_assoc,mul_nonsing_inv _ q]
  · rwa [second,transpose_mul,transpose_transpose]

def dual (E B : Thin m r) := E * (Bᵀ*E)⁻¹

theorem Chart.inverse (x : Chart E Z A B) : (dual E B)ᵀ * B = 1 := by
  apply back_pair
  rw [dual,← Matrix.mul_assoc,mul_nonsing_inv _ x.reg]

theorem Chart.rank (x : Chart E Z A B) : Z.rank=r := by
  apply le_antisymm
  · rw [x.prod]
    exact (rank_mul_le_left _ _).trans (by simpa using rank_le_card_width A)
  · have w := (rank_mul_le_left (Eᵀ*Z) E).trans (rank_mul_le_right _ _)
    rwa [x.corner,rank_of_det_ne_zero (isUnit_iff_ne_zero.mp x.reg),Fintype.card_fin] at w

def mult (D Y : Thin m r) := -(Dᵀ * std m ℂ * Y)
theorem extract {D : Thin m r} (v : Dᵀ*A=1) (S : Sq r ℂ) :
    mult D (std m ℂ*A*S) = S := by
  rw [mult,← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc Dᵀ,
    std_square,Matrix.mul_neg,Matrix.mul_one,Matrix.neg_mul,v,Matrix.neg_mul,Matrix.one_mul,neg_neg]

theorem recover {D : Thin m r} (v : Dᵀ*A=1) (a : skew (Y*Aᵀ*std m ℂ)) :
    (mult D Y)ᵀ = -mult D Y ∧ Y=std m ℂ*A*mult D Y := by
  have b : std m ℂ*A*Yᵀ = Y*Aᵀ*std m ℂ := by
    simpa only [skew,transpose_mul,transpose_transpose,std_transpose,Matrix.neg_mul,
      neg_inj,Matrix.mul_assoc] using a
  have d : Y=std m ℂ*A*(-(mult D Y)ᵀ) := by
    rw [mult,transpose_neg,neg_neg,transpose_mul,transpose_mul,std_transpose,transpose_transpose,
      Matrix.neg_mul,Matrix.mul_neg,Matrix.mul_neg,← Matrix.mul_assoc, b,
      ← Matrix.mul_assoc,Matrix.mul_assoc (Y*Aᵀ),std_square,Matrix.mul_neg,Matrix.mul_one,
      Matrix.neg_mul,neg_neg,Matrix.mul_assoc,back_pair v,Matrix.mul_one]
  have t := (congrArg (mult D) d).trans (extract v _)
  exact ⟨neg_eq_iff_eq_neg.mp t.symm,by rwa [← t] at d⟩

theorem skew_of {S : Sq r ℂ} (s : Sᵀ = -S) (e : Y=std m ℂ*A*S) :
    skew (Y*Aᵀ*std m ℂ) := by
  simp only [e,skew,transpose_mul,transpose_transpose,std_transpose,s,Matrix.neg_mul,
    Matrix.mul_neg,neg_neg,Matrix.mul_assoc]

theorem Chart.normal (x : Chart E Z A B) (c : central U Z) :
    Aᵀ*std m ℂ*A=0 ∧ Bᵀ*std m ℂ*B=0 ∧
    (mult E ((U-Z)*B))ᵀ = -mult E ((U-Z)*B) ∧
    (U-Z)*B=std m ℂ*A*mult E ((U-Z)*B) ∧
    (mult (dual E B) ((U-Z)ᵀ*A))ᵀ = -mult (dual E B) ((U-Z)ᵀ*A) ∧
    (U-Z)ᵀ*A=std m ℂ*B*mult (dual E B) ((U-Z)ᵀ*A) := by
  have n := incident_iff.mp c
  have a : skew ((U-Z)*B*Aᵀ*std m ℂ) := by
    simpa only [x.prod,transpose_mul,transpose_transpose,Matrix.mul_assoc] using n.2.2
  have b : skew ((U-Z)ᵀ*A*Bᵀ*std m ℂ) := by
    simpa only [x.prod,Matrix.mul_assoc] using n.1.2
  obtain ⟨s,y⟩ := recover x.norm a
  refine ⟨(frame_of_factor ⟨E,x.norm⟩ x.inverse ?_).1,
    (frame_of_factor ⟨_,x.inverse⟩ x.norm ?_).1,s,y,recover x.inverse b⟩
  · rw [← x.prod]
    exact c.1.1
  · simpa only [x.prod,transpose_mul,transpose_transpose] using c.2.1

theorem central_of {S T : Sq r ℂ} (p : Z=A*Bᵀ)
    (a : Aᵀ*std m ℂ*A=0) (b : Bᵀ*std m ℂ*B=0)
    (s : Sᵀ = -S) (t : Tᵀ = -T)
    (y : (U-Z)*B=std m ℂ*A*S) (w : (U-Z)ᵀ*A=std m ℂ*B*T) :
    central U Z := by
  apply incident_iff.mpr
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · have z := congrArg (fun M => B*M*Bᵀ) a
    simpa only [p,transpose_mul,transpose_transpose,Matrix.mul_assoc,Matrix.zero_mul,
      Matrix.mul_zero] using z
  · simpa only [p,Matrix.mul_assoc] using skew_of t w
  · have z := congrArg (fun M => A*M*Aᵀ) b
    simpa only [p,transpose_mul,transpose_transpose,Matrix.mul_assoc,Matrix.zero_mul,
      Matrix.mul_zero] using z
  · simpa only [p,transpose_mul,transpose_transpose,Matrix.mul_assoc] using skew_of s y

end SP03.Series.Gauge
end
