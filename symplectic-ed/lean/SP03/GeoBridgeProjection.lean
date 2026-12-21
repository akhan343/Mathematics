module
public import SP03.GeoBridgeSlice

/-! Surjective equations on the transverse slice, and the exact image of the fixed-tensor tangent space. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Flags.Bridge
open Matrix Gauge
variable {m r : ℕ} {U Z W : ComplexMat m} {A B : Tall m r ℂ} {K : Sq r ℂ}

variable {h : ℕ} {V T G H : Box r h} {E F P Q : Tall m r ℂ}

def mixed (W : ComplexMat m) (A B : Tall m r ℂ) (G H : Box r h) :
    Slice m h × Slice m h →ₗ[ℂ] Sq h ℂ where
  toFun x := x.1.1ᵀ*W*(B*H)+(A*G)ᵀ*W*x.2.1
  map_add' x y := by
    simp only [Prod.fst_add,Prod.snd_add,transpose_add,Matrix.add_mul,Matrix.mul_add]
    abel
  map_smul' c x := by simp [smul_add]

theorem mixed_project (c : Aᵀ*W*B=0) (E F : Tall m r ℂ) (G H : Box r h) (x : Dir m r) :
    mixed W A B G H (project A E B F G H x) = Gᵀ*incidenceSpeed W A B x*H := by
  change _ = Gᵀ * step W A B (x.1.val*A) (x.2.1.val*B) * H
  rw [← step_horiz c E F]
  simp only [project,mixed,step,pack,LinearMap.coe_mk,AddHom.coe_mk,transpose_mul,
    Matrix.mul_add,Matrix.add_mul,Matrix.mul_assoc]

def inspectPair (A E B F : Tall m r ℂ) (V T : Box r h) :=
  (inspect A E V).prodMap (inspect B F T)

def tests (W : ComplexMat m) (A E B F : Tall m r ℂ) (V G T H : Box r h) :=
  (inspectPair A E B F V T).prod (mixed W A B G H)

theorem project_pair (p : Critical U A B K) (e : Eᵀ*A=1) (f : Fᵀ*B=1)
    (v : KernelFrame K V G) (t : KernelFrame Kᵀ T H) {x : Dir m r} (z : speed A B K x=0) :
    inspectPair A E B F V T (project A E B F G H x)=0 := by
  obtain ⟨j,k⟩ := speed_fixes e f z
  exact Prod.ext (pack_mem e p.leftIso v (acts x.1.property _) j)
      (pack_mem f p.rightIso t (acts x.2.1.property _) k)

theorem lift_pair (p : Critical U A B K)
    (v : KernelFrame K V G) (t : KernelFrame Kᵀ T H)
    {y : Slice m h × Slice m h} (u : inspectPair A E B F V T y=0) :
    ∃ x, speed A B K x=0 ∧ project A E B F G H x=y := by
  have k : inspect A E V y.1=0 := congrArg Prod.fst u
  have l : inspect B F T y.2=0 := congrArg Prod.snd u
  obtain ⟨a,j,w⟩ := unpack_mem v k
  obtain ⟨b,z,g⟩ := unpack_mem t l
  obtain ⟨x,c,d,o⟩ := (full_chart p.left p.right (0 : Sq r ℂ)).mp ⟨a,b⟩
  refine ⟨x,?_,?_⟩
  · have r : K*(y.2.1*Tᵀ)ᵀ=0 := by simpa using congrArg Matrix.transpose z
    rw [speed_expand,← c,← d,← o,matrix,matrix,matrix,j,Matrix.mul_assoc A,r,
      Matrix.zero_mul,Matrix.mul_zero,Matrix.mul_zero,Matrix.zero_mul,zero_add,zero_add]
  change (_,_) = y
  rw [← c,← d,w,g]

theorem mixed_onto (a : AlgebraicIndependent ℚ (flat U)) (p : Critical U A B K)
    (e : Eᵀ*A=1) (f : Fᵀ*B=1) (v : KernelFrame K V G) (t : KernelFrame Kᵀ T H)
    (D : Sq h ℂ) :
    ∃ y, inspectPair A E B F V T y=0 ∧ mixed (U-matrix A B K) A B G H y=D := by
  obtain ⟨x,z,w⟩ := incidence_onto (D:=V*D*Tᵀ) a p
    (by rw [← Matrix.mul_assoc,← Matrix.mul_assoc,v.null,Matrix.zero_mul,Matrix.zero_mul])
    (by rw [Matrix.mul_assoc,t.transpose,Matrix.mul_zero])
  refine ⟨_,project_pair p e f v t z,?_⟩
  rw [mixed_project p.core,w,← Matrix.mul_assoc,← Matrix.mul_assoc,v.left,
      Matrix.one_mul,Matrix.mul_assoc,t.back,Matrix.mul_one]

theorem tests_onto (a : AlgebraicIndependent ℚ (flat U)) (p : Critical U A B K)
    (e : Eᵀ*A=1) (f : Fᵀ*B=1) (v : KernelFrame K V G) (t : KernelFrame Kᵀ T H) :
    Function.Surjective (tests (U-matrix A B K) A E B F V G T H) := by
  rintro ⟨⟨b,c⟩,D⟩
  obtain ⟨x,rfl⟩ := inspect_onto e p.leftIso V b
  obtain ⟨y,rfl⟩ := inspect_onto f p.rightIso T c
  obtain ⟨u,l,k⟩ := mixed_onto a p e f v t (D-mixed (U-matrix A B K) A B G H (x,y))
  refine ⟨u+(x,y),?_⟩
  rw [tests,LinearMap.prod_apply,Function.prod,map_add,map_add,l,k,zero_add,sub_add_cancel]
  rfl

def fixed (U : ComplexMat m) (A B : Tall m r ℂ) (K : Sq r ℂ) :=
  LinearMap.ker (velocity A B K) ⊓ LinearMap.ker (pairVariation (U-matrix A B K) A B)

theorem projected (p : Critical U A B K) (e : Eᵀ*A=1) (f : Fᵀ*B=1)
    (v : KernelFrame K V G) (t : KernelFrame Kᵀ T H) :
    (fixed U A B K).map (project A E B F G H) =
      LinearMap.ker (tests (U-matrix A B K) A E B F V G T H) := by
  ext y
  rw [LinearMap.mem_ker,tests,LinearMap.prod_apply,Function.prod,Prod.ext_iff,Prod.fst_zero,Prod.snd_zero]
  dsimp only
  constructor
  · rintro ⟨x,⟨u,k⟩,rfl⟩
    have g : incidenceSpeed (U-matrix A B K) A B x=0 := LinearMap.mem_ker.mp k
    refine ⟨project_pair p e f v t (LinearMap.mem_ker.mp u),?_⟩
    rw [mixed_project p.core,g,Matrix.mul_zero,Matrix.zero_mul]
  rintro ⟨b,c⟩
  obtain ⟨x,z,rfl⟩ := lift_pair p v t b
  obtain ⟨l,u⟩ := step_range p z
  rw [mixed_project p.core,cut_zero v t l u] at c
  exact ⟨x,⟨LinearMap.mem_ker.mpr z,LinearMap.mem_ker.mpr c⟩,rfl⟩

end SP03.Series.Flags.Bridge
end
