module
public import SP03.GeoBridgePerturb

/-! A frame formula for the differential from extension flags to the
projective Hessian radical. All spaces and maps here are over ℂ. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Flags.Bridge
open Matrix Gauge Module
variable {m n r : ℕ} {U Z W : ComplexMat m} {A B : Tall m r ℂ} {K : Sq r ℂ}
    {P Q : Plane n} {L R : Rect m n ℂ} {d : Fin n → ℂ} {C D : Tall n r ℂ}

/-- A presentation of the extension P. The columns of A are a sum of
fixed-image columns and lifts of the spanning columns C of P. The
first condition only requires that the two ambient images split. -/
structure Presented (A : Tall m r ℂ) (Z : ComplexMat m) (L : Rect m n ℂ)
    (P : Plane n) (C : Tall n r ℂ) : Prop where
  split : ∃ π : Rect n m ℂ, π*L=1 ∧ π*Z=0
  decomp : ∃ E : Tall m r ℂ, A=Z*E+L*C
  span : LinearMap.range C.mulVecLin=P

theorem Presented.project (h : Presented A Z L P C) {π : Rect n m ℂ}
    (l : π*L=1) (z : π*Z=0) : π*A=C := by
  obtain ⟨E,e⟩ := h.decomp
  rw [e,Matrix.mul_add,← Matrix.mul_assoc,z,Matrix.zero_mul,zero_add,← Matrix.mul_assoc,l,
    Matrix.one_mul]

theorem Presented.unique (h : Presented A Z L P C) (j : Presented A Z L P D) : C=D := by
  obtain ⟨π,l,z⟩ := h.split
  exact (h.project l z).symm.trans (j.project l z)

theorem Presented.kills (h : Presented A (matrix A B K) L P C) (b : LeftInv B) :
    C*K=0 := by
  obtain ⟨π,l,z⟩ := h.split
  obtain ⟨F,f⟩ := b
  have t := congrArg Matrix.transpose f
  rw [transpose_mul,transpose_transpose,transpose_one] at t
  have s := congrArg (· * F) z
  simpa only [matrix,Matrix.mul_assoc,t,Matrix.mul_one,Matrix.zero_mul,
    ← h.project l z] using s

theorem Presented.vertical {H : Sq r ℂ} {a : EndSpace n}
    (h : Presented A Z L P C) (e : L*(LinearMap.toMatrix' a*C)=A*H) :
    preserves P a := by
  obtain ⟨π,l,z⟩ := h.split
  have f := congrArg (π * ·) e
  rw [← Matrix.mul_assoc,l,Matrix.one_mul,← Matrix.mul_assoc,h.project l z] at f
  rw [← h.span]
  rintro _ ⟨x,rfl⟩
  exact ⟨H *ᵥ x,by rw [mulVecLin_apply,mulVecLin_apply,mulVec_mulVec,← f,← mulVec_mulVec,
    LinearMap.toMatrix'_mulVec]⟩

theorem Presented.column (h : Presented A Z L P C) (i : Fin r) :
    (fun k => C k i) ∈ P := by
  rw [← h.span]
  exact ⟨Pi.single i 1,by ext k; simp [mulVec,dotProduct,Pi.single_apply]⟩

theorem form_column (M : ComplexMat n) (C D : Tall n r ℂ) (i j : Fin r) :
    (Cᵀ*M*D) i j = form M (fun k => C k i) (fun k => D k j) := by
  simp only [form,Matrix.mul_apply,Matrix.transpose_apply,Finset.sum_mul]
  rw [Finset.sum_comm]

theorem form_motion (M : ComplexMat n) (C D : Tall n r ℂ)
    {a b : EndSpace n} (h : ∀ i, (fun k => C k i) ∈ P)
    (j : ∀ i, (fun k => D k i) ∈ Q) (t : tangent M P Q a b) :
    (LinearMap.toMatrix' a*C)ᵀ*M*D+Cᵀ*M*(LinearMap.toMatrix' b*D)=0 := by
  have col (c : EndSpace n) (G : Tall n r ℂ) (i : Fin r) :
      (fun k => (LinearMap.toMatrix' c*G) k i) = c (fun k => G k i) :=
    LinearMap.toMatrix'_mulVec _ _
  ext i k
  rw [Matrix.add_apply,Matrix.zero_apply,form_column,form_column,col,col]
  exact t _ (h i) _ (j k)

theorem transport_motion {Z' M : ComplexMat m} {a b : EndSpace n}
    (h : Presented A Z L P C) (j : Presented B Z' R Q D)
    (l : Lᵀ*M*Z'=0) (k : Zᵀ*M*R=0)
    (t : tangent (Lᵀ*M*R) P Q a b) :
    (L*(LinearMap.toMatrix' a*C))ᵀ*M*B+Aᵀ*M*(R*(LinearMap.toMatrix' b*D))=0 := by
  have e := form_motion _ C D h.column j.column t
  obtain ⟨E,rfl⟩ := h.decomp
  obtain ⟨F,rfl⟩ := j.decomp
  rw [transpose_mul,Matrix.mul_add,transpose_add,transpose_mul,transpose_mul,
    Matrix.add_mul,Matrix.add_mul]
  rw [Matrix.mul_assoc _ _ (Z'*F),Matrix.mul_assoc _ Lᵀ (M*_),← Matrix.mul_assoc Lᵀ,
    ← Matrix.mul_assoc (Lᵀ*M),l,Matrix.zero_mul,Matrix.mul_zero,zero_add]
  rw [Matrix.mul_assoc Eᵀ,← Matrix.mul_assoc (Eᵀ*_) R,Matrix.mul_assoc Eᵀ,k,
    Matrix.mul_zero,Matrix.zero_mul,zero_add]
  simpa only [transpose_mul,Matrix.mul_assoc] using e

theorem skew_cross (s : Zᵀ*std m ℂ*L=0) : Lᵀ*std m ℂ*Z=0 := by
  have h := congrArg Matrix.transpose s
  simpa only [transpose_mul,transpose_transpose,std_transpose,Matrix.neg_mul,Matrix.mul_neg,
    ← Matrix.mul_assoc,transpose_zero,neg_eq_zero] using h

def lowerLifts (U Z : ComplexMat m) (L R : Rect m n ℂ) (P Q : Plane n) :=
  lifts (Lᵀ*std m ℂ*L) (Rᵀ*std m ℂ*R) (Lᵀ*(U-Z)*R) P Q

theorem lift_extension (p : Critical U A B K) (v : Adapted U (matrix A B K) L R d)
    (h : Presented A (matrix A B K) L P C) (j : Presented B (matrix A B K)ᵀ R Q D)
    {y : Motions n} (t : y ∈ lowerLifts U (matrix A B K) L R P Q) :
    ∃ x ∈ fixed U A B K, x.1.val*A=L*(LinearMap.toMatrix' y.1*C) ∧
      x.2.1.val*B=R*(LinearMap.toMatrix' y.2*D) := by
  have r : (matrix A B K)ᵀᵀ*std m ℂ*R=0 := by rw [transpose_transpose]; exact v.right
  have a := transport_motion h h (skew_cross v.left) v.left t.1
  have b := transport_motion j j (skew_cross r) r t.2.1
  obtain ⟨l,k⟩ := cross_blocks p.centre v
  have e := transport_motion h j l k t.2.2
  obtain ⟨x,f,g,q⟩ := (full_chart p.left p.right (0 : Sq _ ℂ)).mp ⟨a,b⟩
  refine ⟨x,⟨LinearMap.mem_ker.mpr ?_,LinearMap.mem_ker.mpr ?_⟩,f.symm,g.symm⟩
  · have u := h.kills p.right
    have i : Presented B (matrix B A Kᵀ) R Q D := by
      simpa only [matrix,transpose_mul,transpose_transpose,Matrix.mul_assoc] using j
    have w := congrArg Matrix.transpose (i.kills p.left)
    rw [transpose_mul,transpose_transpose,transpose_zero] at w
    change speed A B K x=0
    rw [speed_expand,← f,← g,← q]
    simp only [matrix,transpose_mul,Matrix.mul_assoc,u,
      ← Matrix.mul_assoc K Dᵀ,w,Matrix.mul_zero,Matrix.zero_mul,add_zero]
  · change (x.1.val*A)ᵀ*(U-matrix A B K)*B+Aᵀ*(U-matrix A B K)*(x.2.1.val*B)=0
    rw [← f,← g]
    exact e

/-- When one projection of a relation is onto, the other has smaller
kernel, and the first target is no larger, the relation determines a
unique isomorphism. No choice of a right inverse survives in the result. -/
theorem unique_graph {I V W : Type} [AddCommGroup I] [Module ℂ I]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
    (f : I →ₗ[ℂ] V) (g : I →ₗ[ℂ] W)
    (dim : finrank ℂ V ≤ finrank ℂ W) (s : Function.Surjective g)
    (k : ∀ x, f x=0 → g x=0) :
    ∃! e : W ≃ₗ[ℂ] V, ∀ x, e (g x)=f x := by
  obtain ⟨j,hj⟩ := g.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr s)
  have h (y : W) : g (j y)=y := LinearMap.congr_fun hj y
  have a (x y : I) (e : f x=f y) : g x=g y :=
    sub_eq_zero.mp (by rw [← map_sub]; exact k _ (by rw [map_sub,e,sub_self]))
  have inj : Function.Injective (f.comp j) := by
    intro y z e
    simpa only [h] using a _ _ e
  have dimEq := le_antisymm dim (LinearMap.finrank_le_finrank_of_injective inj)
  have surj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dimEq.symm).mp inj
  let e : W ≃ₗ[ℂ] V := LinearEquiv.ofBijective (f.comp j) ⟨inj,surj⟩
  have he (x : I) : e (g x)=f x := by
    obtain ⟨y,r⟩ := surj (f x)
    have t := a (j y) x r
    rw [h] at t
    rw [← t]
    exact r
  refine ⟨e,he,?_⟩
  intro t ht
  ext y
  obtain ⟨x,rfl⟩ := s y
  exact (ht x).trans (he x).symm

def extensionRelation (U : ComplexMat m) (A B : Tall m r ℂ) (K : Sq r ℂ)
    (L R : Rect m n ℂ) (P Q : Plane n) (C D : Tall n r ℂ) :
    Submodule ℂ (Dir m r × Motions n) where
  carrier := { z | z.1 ∈ fixed U A B K ∧ z.2 ∈ lowerLifts U (matrix A B K) L R P Q ∧
    z.1.1.val*A=L*(LinearMap.toMatrix' z.2.1*C) ∧
    z.1.2.1.val*B=R*(LinearMap.toMatrix' z.2.2*D) }
  zero_mem' := ⟨Submodule.zero_mem _,Submodule.zero_mem _,by simp,by simp⟩
  add_mem' := by
    intro x y h j
    refine ⟨Submodule.add_mem _ h.1 j.1,Submodule.add_mem _ h.2.1 j.2.1,?_,?_⟩
    · simp only [Prod.fst_add,Prod.snd_add,Submodule.coe_add,Matrix.add_mul,
        map_add,Matrix.mul_add,h.2.2.1,j.2.2.1]
    · simp only [Prod.fst_add,Prod.snd_add,Submodule.coe_add,Matrix.add_mul,
        map_add,Matrix.mul_add,h.2.2.2,j.2.2.2]
  smul_mem' := by
    intro c x h
    refine ⟨Submodule.smul_mem _ c h.1,Submodule.smul_mem _ c h.2.1,?_,?_⟩
    · simp [h.2.2.1]
    · simp [h.2.2.2]

variable (u : AlgebraicIndependent ℚ (flat U)) (p : Critical U A B K)
    (z : matrix A B K≠0) (L R P Q C D)

def pushUpper : extensionRelation U A B K L R P Q C D →ₗ[ℂ]
    LinearMap.ker (quotientHess u p z) where
  toFun x := ⟨(trivialMotion A B K).mkQ x.val.1,by
    rw [clean]
    exact ⟨_,x.property.1,rfl⟩⟩
  map_add' _ _ := Subtype.ext (map_add (trivialMotion A B K).mkQ _ _)
  map_smul' _ _ := Subtype.ext (map_smul (trivialMotion A B K).mkQ _ _)

variable (U A B K)

def pushLower : extensionRelation U A B K L R P Q C D →ₗ[ℂ]
    directionsAt U (matrix A B K) L R P Q where
  toFun x := ⟨(vertical P Q).mkQ x.val.2,⟨_,x.property.2.1,rfl⟩⟩
  map_add' _ _ := Subtype.ext (map_add (vertical P Q).mkQ _ _)
  map_smul' _ _ := Subtype.ext (map_smul (vertical P Q).mkQ _ _)

variable {U A B K L R P Q C D}

section Arbitrary
variable {k : ℕ}

abbrev Grass (P : Plane n) := P →ₗ[ℂ] (Space n ⧸ P)

def moveGrass (P : Plane n) : EndSpace n →ₗ[ℂ] Grass P where
  toFun H := P.mkQ.comp (H.comp P.subtype)
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

theorem moveGrass_onto (P : Plane n) : Function.Surjective (moveGrass P) := by
  intro f
  obtain ⟨j,hj⟩ := P.mkQ.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr P.mkQ_surjective)
  obtain ⟨H,h⟩ := (j.comp f).exists_extend
  refine ⟨H,?_⟩
  change P.mkQ.comp (H.comp P.subtype)=f
  rw [h,← LinearMap.comp_assoc,hj,LinearMap.id_comp]

theorem moveGrass_rank (p : finrank ℂ P=k) : finrank ℂ (Grass P) = k*(2*n-k) := by
  have h := P.finrank_quotient_add_finrank
  rw [p] at h
  have r : finrank ℂ (Space n) = 2*n := by simp [Space,Idx,two_mul]
  rw [r] at h
  unfold Grass
  rw [Module.finrank_linearMap,p,show finrank ℂ (Space n ⧸ P) = 2*n-k by omega]

theorem moveGrass_vertical {a : EndSpace n} (h : preserves P a) : moveGrass P a=0 := by
  ext x
  exact (Submodule.Quotient.mk_eq_zero P).mpr (h _ x.property)

theorem changes_min (p : finrank ℂ P=k) (q : finrank ℂ Q=k) :
    2*(k*(2*n-k)) ≤ finrank ℂ (Changes P Q) := by
  let g := (moveGrass P).prodMap (moveGrass Q)
  have h : vertical P Q ≤ LinearMap.ker g := by
    intro x a
    exact LinearMap.mem_ker.mpr (Prod.ext (moveGrass_vertical a.1) (moveGrass_vertical a.2))
  have s : Function.Surjective ((vertical P Q).liftQ g h) := by
    rintro ⟨a,b⟩
    obtain ⟨x,rfl⟩ := moveGrass_onto P a
    obtain ⟨y,rfl⟩ := moveGrass_onto Q b
    exact ⟨(vertical P Q).mkQ (x,y),rfl⟩
  have v := LinearMap.finrank_le_finrank_of_surjective s
  rw [Module.finrank_prod,moveGrass_rank p,moveGrass_rank q,← two_mul] at v
  exact v

def bilinearChange (M : ComplexMat n) (a b : EndSpace n) (x y : Space n) :=
  form M (a x) y + form M x (b y)

theorem skew_change {M : ComplexMat n} (h : Mᵀ= -M) (a : EndSpace n) (x y : Space n) :
    bilinearChange M a a x y = - bilinearChange M a a y x := by
  have r (u v : Space n) : form M u v = -form M v u := by
    unfold form
    rw [Finset.sum_comm,← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have e : M j i= -M i j := congrFun (congrFun h i) j
    rw [e]; ring
  unfold bilinearChange
  rw [r (a x) y,r x (a y)]
  ring

theorem basis_test (M : ComplexMat n) (a b : EndSpace n)
    (s : Basis (Fin k) ℂ P) (t : Basis (Fin k) ℂ Q) :
    (∀ i j, bilinearChange M a b (s i) (t j)=0) ↔ tangent M P Q a b := by
  refine ⟨?_,fun h i j => h _ (s i).property _ (t j).property⟩
  intro h x hx y hy
  let f : P →ₗ[ℂ] ℂ := {
    toFun := fun z => bilinearChange M a b z y
    map_add' := by intros; simp only [bilinearChange,Submodule.coe_add,map_add,form_add_left]; ring
    map_smul' := by intros; simp [bilinearChange,form_smul_left,mul_add] }
  suffices e : f=0 from LinearMap.congr_fun e ⟨x,hx⟩
  apply s.ext
  intro i
  let g : Q →ₗ[ℂ] ℂ := {
    toFun := fun z => bilinearChange M a b (s i) z
    map_add' := by intros; simp only [bilinearChange,Submodule.coe_add,map_add,form_add_right]; ring
    map_smul' := by intros; simp [bilinearChange,form_smul_right,mul_add] }
  have e : g=0 := t.ext (h i)
  exact LinearMap.congr_fun e ⟨y,hy⟩

theorem half_test {M : ComplexMat n} (h : Mᵀ= -M) (a : EndSpace n)
    (s : Basis (Fin k) ℂ P) :
    (∀ i : Cells k, bilinearChange M a a (s i.val.1) (s i.val.2)=0) ↔ tangent M P P a a := by
  rw [← basis_test M a a s s]
  refine ⟨?_,fun g i => g _ _⟩
  intro g i j
  rcases lt_trichotomy i j with l|rfl|l
  · exact g ⟨(i,j),l⟩
  · have t := skew_change h a (s i) (s i)
    linear_combination t / 2
  · rw [skew_change h]
    exact neg_eq_zero.mpr (g ⟨(j,i),l⟩)

abbrev TestSpace (k : ℕ) := (Cells k → ℂ) × (Cells k → ℂ) × (Fin k × Fin k → ℂ)

def testMap (M N T : ComplexMat n) (s : Basis (Fin k) ℂ P) (t : Basis (Fin k) ℂ Q) :
    Motions n →ₗ[ℂ] TestSpace k where
  toFun x := (fun i => bilinearChange M x.1 x.1 (s i.val.1) (s i.val.2),
    fun i => bilinearChange N x.2 x.2 (t i.val.1) (t i.val.2),
    fun i => bilinearChange T x.1 x.2 (s i.1) (t i.2))
  map_add' _ _ := by
    ext <;> simp [bilinearChange,form_add_left,form_add_right] <;> ring
  map_smul' _ _ := by
    ext <;> simp [bilinearChange,form_smul_left,form_smul_right,mul_add]

theorem testMap_ker {M N T : ComplexMat n} (h : Mᵀ= -M) (j : Nᵀ= -N)
    (s : Basis (Fin k) ℂ P) (t : Basis (Fin k) ℂ Q) :
    LinearMap.ker (testMap M N T s t)=lifts M N T P Q := by
  ext x
  rw [LinearMap.mem_ker,Prod.ext_iff,Prod.ext_iff,funext_iff,funext_iff,funext_iff]
  change (∀ i : Cells k, bilinearChange M x.1 x.1 (s i.val.1) (s i.val.2)=0) ∧
    (∀ i : Cells k, bilinearChange N x.2 x.2 (t i.val.1) (t i.val.2)=0) ∧
    (∀ i : Fin k × Fin k, bilinearChange T x.1 x.2 (s i.1) (t i.2)=0) ↔
    tangent M P P x.1 x.1 ∧ tangent N Q Q x.2 x.2 ∧ tangent T P Q x.1 x.2
  rw [half_test h,half_test j,← basis_test T x.1 x.2 s t,Prod.forall]

theorem testMap_bound {M N T : ComplexMat n} (h : Mᵀ= -M) (j : Nᵀ= -N)
    (p : finrank ℂ P=k) (q : finrank ℂ Q=k)
    (a : nullPlane M P P) (b : nullPlane N Q Q) (c : nullPlane T P Q)
    (s : Basis (Fin k) ℂ P) (t : Basis (Fin k) ℂ Q) :
    2*(k*(2*n-k)) ≤ finrank ℂ (LinearMap.range (testMap M N T s t))+finrank ℂ (velocities M N T P Q) := by
  let f := testMap M N T s t
  have kf : LinearMap.ker f.rangeRestrict=lifts M N T P Q := by
    rw [LinearMap.ker_rangeRestrict]
    exact testMap_ker h j s t
  have v : vertical P Q ≤ LinearMap.ker f.rangeRestrict := by rw [kf]; exact zero_lifts a b c
  have surr : Function.Surjective f.rangeRestrict := by
    rintro ⟨_,x,rfl⟩
    exact ⟨x,rfl⟩
  have e := quotient_balance _ surr _ v
  rw [kf] at e
  refine (changes_min p q).trans ?_
  change finrank ℂ (Motions n ⧸ vertical P Q) ≤ _
  exact e.symm.le

theorem testSpace_rank (k : ℕ) : finrank ℂ (TestSpace k)=k*(k-1)+k*k := by
  simp only [TestSpace,Module.finrank_prod,Module.finrank_pi,Fintype.card_prod,Fintype.card_fin]
  rw [← rank_cells]
  omega

theorem testMap_min {M N T : ComplexMat n} (h : Mᵀ= -M) (j : Nᵀ= -N)
    (p : finrank ℂ P=k) (q : finrank ℂ Q=k)
    (a : nullPlane M P P) (b : nullPlane N Q Q) (c : nullPlane T P Q) :
    2*(k*(2*n-k)) ≤ k*(k-1)+k*k+finrank ℂ (velocities M N T P Q) := by
  let s := Module.finBasisOfFinrankEq ℂ P p
  let t := Module.finBasisOfFinrankEq ℂ Q q
  rw [← testSpace_rank]
  exact (testMap_bound h j p q a b c s t).trans (Nat.add_le_add_right (Submodule.finrank_le _) _)

/-- The expected excess is a lower bound for the dimension of the
linearized extension equations, even away from the diagonal field zeros. -/
theorem extension_min (b : r≤m) (v : Adapted U (matrix A B K) L R d)
    (w : n=m-(matrix A B K).rank)
    (f : finrank ℂ P=r-(matrix A B K).rank) (g : finrank ℂ Q=r-(matrix A B K).rank)
    (a : nullPlane (Lᵀ*std m ℂ*L) P P) (c : nullPlane (Rᵀ*std m ℂ*R) Q Q)
    (e : nullPlane (Lᵀ*(U-matrix A B K)*R) P Q) :
    finrank ℂ (LinearMap.ker (quotientHess u p z)) ≤
    finrank ℂ (directionsAt U (matrix A B K) L R P Q) := by
  have l : (Lᵀ*std m ℂ*L)ᵀ= -(Lᵀ*std m ℂ*L) := by rw [v.lgram,jd_skew]
  have i : (Rᵀ*std m ℂ*R)ᵀ= -(Rᵀ*std m ℂ*R) := by rw [v.rgram,std_transpose]
  have h := testMap_min l i f g a c e
  have j : (matrix A B K).rank ≤ r := by
    rw [factor_rank p]
    simpa using (rank_le_card_width K)
  rw [nullity u p z b]
  unfold directionsAt
  generalize (matrix A B K).rank=l' at *
  generalize he : r-l'=k' at *
  have t : 2*n-k' = 2*(m-r)+k' := by omega
  have q : k'*(k'-1)+k'=k'*k' := by cases k' <;> simp [Nat.mul_add]
  rw [t] at h
  nlinarith

end Arbitrary


/-- The differential on extension flags is uniquely characterized by the frame
formula. In particular its value on a quotient tangent vector is independent
of all choices of generator lifts. -/
theorem extension_differential (b : r≤m) (v : Adapted U (matrix A B K) L R d)
    (w : n=m-(matrix A B K).rank)
    (f : finrank ℂ P=r-(matrix A B K).rank) (g : finrank ℂ Q=r-(matrix A B K).rank)
    (a : nullPlane (Lᵀ*std m ℂ*L) P P) (c : nullPlane (Rᵀ*std m ℂ*R) Q Q)
    (e : nullPlane (Lᵀ*(U-matrix A B K)*R) P Q)
    (h : Presented A (matrix A B K) L P C) (j : Presented B (matrix A B K)ᵀ R Q D) :
    ∃! e : directionsAt U (matrix A B K) L R P Q ≃ₗ[ℂ] LinearMap.ker (quotientHess u p z),
       ∀ x, e (pushLower U A B K P Q L R C D x) = pushUpper P Q L R C D u p z x := by
  refine unique_graph (I := ↥(extensionRelation U A B K L R P Q C D))
    (V := ↥(LinearMap.ker (quotientHess u p z)))
    (W := ↥(directionsAt U (matrix A B K) L R P Q))
    (pushUpper P Q L R C D u p z) (pushLower U A B K P Q L R C D)
    (extension_min u p z b v w f g a c e) ?_ ?_
  · rintro ⟨_,a,t,rfl⟩
    obtain ⟨x,k,l,s⟩ := lift_extension p v h j t
    exact ⟨⟨(x,a),k,t,l,s⟩,rfl⟩
  · intro x e
    have t : (trivialMotion A B K).mkQ x.val.1=0 := congrArg Subtype.val e
    have s := (Submodule.Quotient.mk_eq_zero (trivialMotion A B K)).mp t
    obtain ⟨H,J,l,k,_⟩ := s
    apply Subtype.ext
    apply (Submodule.Quotient.mk_eq_zero (vertical P Q)).mpr
    exact ⟨h.vertical (x.property.2.2.1.symm.trans l),j.vertical (x.property.2.2.2.symm.trans k)⟩

include u p z in
/-- Surjectivity of the defining equations at each presented extension, in
arbitrary bases for the two transverse planes. -/
theorem extension_regular (b : r≤m) (v : Adapted U (matrix A B K) L R d)
    (w : n=m-(matrix A B K).rank)
    (f : finrank ℂ P=r-(matrix A B K).rank) (g : finrank ℂ Q=r-(matrix A B K).rank)
    (a : nullPlane (Lᵀ*std m ℂ*L) P P) (c : nullPlane (Rᵀ*std m ℂ*R) Q Q)
    (e : nullPlane (Lᵀ*(U-matrix A B K)*R) P Q)
    (h : Presented A (matrix A B K) L P C) (j : Presented B (matrix A B K)ᵀ R Q D)
    (s : Basis (Fin (r-(matrix A B K).rank)) ℂ P)
    (t : Basis (Fin (r-(matrix A B K).rank)) ℂ Q) :
    Function.Surjective (testMap (Lᵀ*std m ℂ*L) (Rᵀ*std m ℂ*R) (Lᵀ*(U-matrix A B K)*R) s t) := by
  obtain ⟨i,_,_⟩ := extension_differential u p z b v w f g a c e h j
  have d0 := i.finrank_eq
  rw [nullity u p z b] at d0
  unfold directionsAt at d0
  have l : (Lᵀ*std m ℂ*L)ᵀ= -(Lᵀ*std m ℂ*L) := by rw [v.lgram,jd_skew]
  have i' : (Rᵀ*std m ℂ*R)ᵀ= -(Rᵀ*std m ℂ*R) := by rw [v.rgram,std_transpose]
  have o := testMap_bound l i' f g a c e s t
  rw [d0] at o
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  refine le_antisymm (Submodule.finrank_le _) ?_
  rw [testSpace_rank]
  have j' : (matrix A B K).rank ≤ r := by
    rw [factor_rank p]
    simpa using (rank_le_card_width K)
  have t' : 2*n-(r-(matrix A B K).rank) = 2*(m-r)+(r-(matrix A B K).rank) := by omega
  rw [t'] at o
  have q (k : ℕ) : k*(k-1)+k=k*k := by cases k <;> simp [Nat.mul_add]
  nlinarith [q (r-(matrix A B K).rank)]


/-- A splitting with a prescribed isomorphism onto the radical, so that the
second block realizes the actual extension tangent map. -/
theorem split_with {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {T : V →ₗ[ℂ] Dual ℂ V} {k : ℕ} (g : Coord k ≃ₗ[ℂ] LinearMap.ker T) :
    ∃ l, ∃ e : BasisChange V l k, Splits T e ∧ ∀ y, e (0,y) = (g y).val := by
  obtain ⟨N,h⟩ := (LinearMap.ker T).exists_isCompl
  let i := (coordinates N).symm
  let e := (i.prodCongr g).trans (N.prodEquivOfIsCompl _ h.symm)
  refine ⟨_,e,?_,?_⟩
  · intro x
    change T ((i x.1).val+(g x.2).val)=0 ↔ x.1=0
    rw [map_add,LinearMap.mem_ker.mp (g x.2).property,add_zero]
    constructor
    · intro t
      have w : (i x.1).val=0 := (Submodule.disjoint_def.mp h.disjoint) _
        (LinearMap.mem_ker.mpr t) (i x.1).property
      exact (map_eq_zero_iff _ i.injective).mp (Subtype.ext w)
    intro t
    rw [t,map_zero,Submodule.coe_zero,map_zero]
  · intro y
    change (i 0).val+(g y).val=(g y).val
    rw [map_zero,Submodule.coe_zero,zero_add]

/-- For any coordinates on the true extension tangent at a field zero,
one can choose normal coordinates realizing the frame formula. Every
splitting realizing this formula gives the same real sign. -/
theorem extension_orientation (b : r≤m) (v : Adapted U (matrix A B K) L R d)
    (y : TransverseZero U (matrix A B K) L R (r-(matrix A B K).rank) P Q)
    (w : n=m-(matrix A B K).rank)
    (h : Presented A (matrix A B K) L P C) (j : Presented B (matrix A B K)ᵀ R Q D)
    {k : ℕ} (g : directionsAt U (matrix A B K) L R P Q ≃ₗ[ℂ] Coord k) :
    (∃ l, ∃ e : BasisChange (Tangent A B K) l k, Splits (quotientHess u p z) e ∧
      ∀ x, e (0,g (pushLower U A B K P Q L R C D x)) = (pushUpper P Q L R C D u p z x).val) ∧
    ∀ l, ∀ e : BasisChange (Tangent A B K) l k, Splits (quotientHess u p z) e →
      ∀ J : Dual ℂ (Tangent A B K) ≃ₗ[ℂ] SplitCoord l k,
      ∀ B' : Coord k ≃ₗ[ℂ] Dual ℂ (Coord k),
      let F := perturb (quotientHess u p z) e J B' g (derivative v y)
      LinearMap.det F ≠ 0 ∧ orientation (LinearMap.det F)=residue v y := by
  constructor
  · obtain ⟨i,t,_⟩ := extension_differential u p z b v w y.1 y.2.1 y.2.2.1
      y.2.2.2.1 y.2.2.2.2.1 h j
    obtain ⟨l,e,s,f⟩ := split_with (g.symm.trans i)
    refine ⟨l,e,s,fun x => ?_⟩
    rw [f,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply,t]
  · intro l e s J B'
    have r := perturb_sign _ e J B' (quotient_symm u p z) s g _ (derivative_inj v y)
    have q := g.finrank_eq
    rw [finrank_pi,Fintype.card_fin] at q
    exact ⟨r.1,r.2.trans (by rw [← q,residue_eq]; exact_mod_cast transverse_sign v y)⟩

#print axioms extension_orientation
#print axioms extension_regular
#print axioms extension_differential
#print axioms Presented.unique

end SP03.Series.Flags.Bridge
end
