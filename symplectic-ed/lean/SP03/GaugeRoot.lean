module
public import SP03.GaugeGuard

/-! The square frame equations. The Gram and isotropy conditions
force the inhomogeneous linear solve to return normalized frames. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge
open Matrix
variable {m r : ℕ}

section
variable {R : Type} [CommRing R] {J U Z : Mat m R} {E A B : Tall m r R} {K L S T : Sq r R}

theorem normalize
    (d : IsUnit (Eᵀ*A).det)
    (k : Bᵀ*B=K) (l : Aᵀ*A=L) (a : Aᵀ*J*A=0) (b : Bᵀ*J*B=0)
    (u : A*K+J*A*S+E*Eᵀ*A-U*B=E)
    (v : B*L+J*B*T-Uᵀ*A=0) : Eᵀ*A=1 := by
  have w : Aᵀ*U*B=L*K := by
    have g := congrArg (fun M => Bᵀ*M) (sub_eq_zero.mp v)
    rw [Matrix.mul_add,← Matrix.mul_assoc,k,← Matrix.mul_assoc,← Matrix.mul_assoc,b,
      Matrix.zero_mul,add_zero] at g
    rw [← l,← k]
    simpa only [transpose_mul,transpose_transpose,Matrix.mul_assoc] using
      congrArg Matrix.transpose (show Bᵀ*(Uᵀ*A)=(Bᵀ*B)*(Aᵀ*A) by rw [← g,k,l])
  have p := congrArg (fun M => Aᵀ*M) u
  rw [Matrix.mul_sub,Matrix.mul_add,Matrix.mul_add,← Matrix.mul_assoc,l,← Matrix.mul_assoc Aᵀ,
    ← Matrix.mul_assoc Aᵀ,a,Matrix.zero_mul,add_zero,← Matrix.mul_assoc Aᵀ U,w,
    add_comm (L*K),add_sub_cancel_right,Matrix.mul_assoc E,← Matrix.mul_assoc] at p
  have reg : IsUnit (Aᵀ*E).det := by
    rwa [← det_transpose,transpose_mul,transpose_transpose]
  have t := congrArg (fun X => (Aᵀ*E)⁻¹*X) p
  rwa [← Matrix.mul_assoc,nonsing_inv_mul _ reg,Matrix.one_mul] at t

theorem laws (n : Eᵀ*A=1) (k : Bᵀ*B=K) (l : Aᵀ*A=L) (p : Z=A*Bᵀ) :
    (A*K+J*A*S+E*Eᵀ*A-U*B=E ∧ B*L+J*B*T-Uᵀ*A=0) ↔
    ((U-Z)*B=J*A*S ∧ (U-Z)ᵀ*A=J*B*T) := by
  rw [Matrix.mul_assoc E,n,Matrix.mul_one,p,transpose_sub,transpose_mul,transpose_transpose,
    Matrix.sub_mul,Matrix.sub_mul,Matrix.mul_assoc A Bᵀ,k,Matrix.mul_assoc B Aᵀ,l]
  constructor
  · rintro ⟨u,v⟩
    rw [← sub_eq_zero] at u
    constructor
    · exact sub_eq_zero.mp (by rw [show U*B-A*K-J*A*S =
        -(A*K+J*A*S+E-U*B-E) by abel,u,neg_zero])
    · exact sub_eq_zero.mp (by rw [show Uᵀ*A-B*L-J*B*T =
        -(B*L+J*B*T-Uᵀ*A) by abel,v,neg_zero])
  · rintro ⟨u,v⟩
    rw [← u,← v]
    constructor <;> abel

end

variable {U Z : ComplexMat m} {E A B : Thin m r} {K L S T : Sq r ℂ}

abbrev Args (r : ℕ) := Sq r ℂ × Sq r ℂ
def sym (X : Sq r ℂ) := (2:ℂ)⁻¹ • (X+Xᵀ)
def alt (X : Sq r ℂ) := (2:ℂ)⁻¹ • (X-Xᵀ)

theorem decompose (X : Sq r ℂ) : sym X + alt X=X := by
  ext
  simp [sym,alt]
  ring

theorem project (k : Kᵀ = K) (s : Sᵀ = -S) : sym (K+S)=K ∧ alt (K+S)=S := by
  unfold sym alt
  rw [transpose_add,k,s]
  constructor <;> ext <;> simp <;> ring

theorem alt_tr (X : Sq r ℂ) : (alt X)ᵀ = -alt X := by
  rw [alt,transpose_smul,transpose_sub,transpose_transpose,← neg_sub,smul_neg]

def system (E : Thin m r) (U : ComplexMat m) (p : Args r) :=
  H E U (sym p.1) (sym p.2) (alt p.1) (alt p.2)
def values (E : Thin m r) (U : ComplexMat m) (p : Args r) :=
  solve E U (sym p.1) (sym p.2) (alt p.1) (alt p.2)

structure Fit (E : Thin m r) (U : ComplexMat m) (p : Args r) (A B : Thin m r) : Prop where
  good : IsUnit (system E U p).det
  sol : join A B = values E U p
  left : IsUnit (Eᵀ*A).det
  right : IsUnit (Bᵀ*E).det
  gramB : Bᵀ*B=sym p.1
  gramA : Aᵀ*A=sym p.2
  isoA : Aᵀ*std m ℂ*A=0
  isoB : Bᵀ*std m ℂ*B=0

variable {p : Args r}

theorem Fit.norm (f : Fit E U p A B) : Eᵀ*A=1 := by
  obtain ⟨u,v⟩ := (solve_iff f.good).mp f.sol
  exact normalize f.left f.gramB f.gramA f.isoA f.isoB u v

theorem Fit.chart (f : Fit E U p A B) : Chart E (A*Bᵀ) A B :=
  ⟨rfl,f.norm,f.right⟩

theorem Fit.normal (f : Fit E U p A B) :
    (U-A*Bᵀ)*B=std m ℂ*A*alt p.1 ∧ (U-A*Bᵀ)ᵀ*A=std m ℂ*B*alt p.2 :=
  (laws f.norm f.gramB f.gramA rfl).mp ((solve_iff f.good).mp f.sol)

theorem Fit.central (f : Fit E U p A B) : central U (A*Bᵀ) :=
  central_of rfl f.isoA f.isoB (alt_tr _) (alt_tr _) f.normal.1 f.normal.2

def params (E : Thin m r) (U Z : ComplexMat m) (A B : Thin m r) : Args r :=
  (Bᵀ*B + mult E ((U-Z)*B),Aᵀ*A + mult (dual E B) ((U-Z)ᵀ*A))

theorem Fit.unique (f : Fit E U p A B) : params E U (A*Bᵀ) A B = p := by
  rw [params,f.normal.1,f.normal.2,extract f.norm,extract f.chart.inverse,f.gramB,f.gramA,
    decompose,decompose]

theorem complete {h : r ≤ m} (a : AlgebraicIndependent ℚ (flat U)) (c : central U Z)
    (x : Chart (incl h ℂ) Z A B) :
    Fit (incl h ℂ) U (params (incl h ℂ) U Z A B) A B := by
  obtain ⟨b,d,s,u,t,v⟩ := x.normal c
  have g := generic_regular a c x
  obtain ⟨k₁,k₂⟩ := project (K := Bᵀ*B) (by rw [transpose_mul,transpose_transpose]) s
  obtain ⟨l₁,l₂⟩ := project (K := Aᵀ*A) (by rw [transpose_mul,transpose_transpose]) t
  constructor
  · simpa only [params,system,k₁,k₂,l₁,l₂] using g
  · simp only [params,values,k₁,k₂,l₁,l₂]
    exact (solve_iff g).mpr ((laws x.norm rfl rfl x.prod).mpr ⟨u,v⟩)
  · rw [x.norm,det_one]
    exact isUnit_one
  · exact x.reg
  · exact k₁.symm
  · exact l₁.symm
  · exact b
  · exact d

def Root (E : Thin m r) (U : ComplexMat m) :=
  {p : Args r // Fit E U p (fstM (values E U p)) (sndM (values E U p))}

def encode (E : Thin m r) (U Z : ComplexMat m) := params E U Z (first E Z) (second E Z)
def decode (E : Thin m r) (U : ComplexMat m) (p : Args r) :=
  fstM (values E U p) * (sndM (values E U p))ᵀ

theorem encode_decode (x : Root E U) : encode E U (decode E U x.val) = x.val := by
  rw [encode,decode,x.property.chart.left,x.property.chart.right,x.property.unique]

theorem canonical (h : r ≤ m) (a : AlgebraicIndependent ℚ (flat U)) (z : Centre U r) :
    Chart (incl h ℂ) z.val (first (incl h ℂ) z.val) (second (incl h ℂ) z.val) := by
  apply chart z.property.2
  rw [block,isUnit_iff_ne_zero]
  exact (corner_rank a z.property.1 h).mpr z.property.2.ge

theorem frames {p : Args r} (f : Fit E U p A B) :
    fstM (values E U p)=A ∧ sndM (values E U p)=B :=
  (join_eq.mp ((split _).trans f.sol.symm))

def correspondence (h : r ≤ m) (a : AlgebraicIndependent ℚ (flat U)) :
    Root (incl h ℂ) U ≃ Centre U r where
  toFun x := ⟨decode (incl h ℂ) U x.val,x.property.central,x.property.chart.rank⟩
  invFun z := ⟨encode (incl h ℂ) U z.val,by
    have f := complete a z.property.1 (canonical h a z)
    rw [encode,(frames f).1,(frames f).2]
    exact f⟩
  left_inv x := Subtype.ext (encode_decode x)
  right_inv z := by
    have c := canonical h a z
    have f := complete a z.property.1 c
    apply Subtype.ext
    change decode (incl h ℂ) U (encode (incl h ℂ) U z.val) = z.val
    rw [decode,encode,(frames f).1,(frames f).2,← c.prod]

end SP03.Series.Gauge
end
