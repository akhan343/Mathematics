module
public import SP03.GeoBridgeImage

/-! A linear slice of the isotropic extension at a singular tensor, with independent defining equations. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Flags.Bridge
open Matrix Gauge
variable {m r : ℕ} {U Z W : ComplexMat m} {A B : Tall m r ℂ} {K : Sq r ℂ}

variable {h : ℕ} {V T G H : Box r h} {E F P Q : Tall m r ℂ}

abbrev Slice (m h : ℕ) := Tall m h ℂ × Sq h ℂ
abbrev Tests (r h : ℕ) := Box r h × Box r h × (Cells h → ℂ)

def asym (S : Sq h ℂ) (i : Cells h) := S i.val.1 i.val.2 - S i.val.2 i.val.1

theorem asym_zero (S : Sq h ℂ) : asym S=0 ↔ Sᵀ=S := by
  constructor
  · intro h; ext i j
    rcases lt_trichotomy i j with k|k|k
    · exact (sub_eq_zero.mp (congrFun h ⟨(i,j),k⟩)).symm
    · rw [k,transpose_apply]
    exact sub_eq_zero.mp (congrFun h ⟨(j,i),k⟩)
  intro j; funext i
  exact sub_eq_zero.mpr (congrArg (fun X => X i.val.2 i.val.1) j)

theorem asym_onto (d : Cells h → ℂ) : ∃ S : Sq h ℂ, asym S=d := by
  refine ⟨Matrix.of (fun i j => if a : i<j then d ⟨(i,j),a⟩ else 0),?_⟩
  funext i
  simp [asym,i.property,not_lt.mpr i.property.le]

def inspect (A E : Tall m r ℂ) (V : Box r h) : Slice m h →ₗ[ℂ] Tests r h where
  toFun x := (Eᵀ*x.1,Aᵀ*std m ℂ*x.1 - V*x.2,asym x.2)
  map_add' x y := by
    simp only [Prod.fst_add,Prod.snd_add,Matrix.mul_add,Prod.mk_add_mk,add_sub_add_comm]
    refine Prod.ext rfl (Prod.ext rfl ?_)
    funext i
    simp only [asym,Matrix.add_apply,Pi.add_apply,add_sub_add_comm]
  map_smul' c x := by
    simp only [Prod.smul_fst,Prod.smul_snd,Matrix.mul_smul,Prod.smul_mk,smul_sub]
    refine Prod.ext rfl (Prod.ext rfl ?_)
    funext i
    simp [asym,mul_sub]

theorem inspect_zero {x : Slice m h} :
    inspect A E V x=0 ↔ Eᵀ*x.1=0 ∧ Aᵀ*std m ℂ*x.1=V*x.2 ∧ x.2ᵀ=x.2 := by
  change (_,_,asym x.2)=((0,0,0) : Tests r h) ↔ _
  rw [Prod.mk.injEq,Prod.mk.injEq,asym_zero,sub_eq_zero]

theorem inspect_onto (e : Eᵀ*A=1) (s : Aᵀ*std m ℂ*A=0) (V : Box r h) :
    Function.Surjective (inspect A E V) := by
  rintro ⟨D,Y,d⟩
  obtain ⟨S,rfl⟩ := asym_onto d
  let N := Y + V*S
  let R := A*(D+Eᵀ*(std m ℂ*E*N))-std m ℂ*E*N
  have f : Eᵀ*R=D := by
    rw [show R= _ from rfl,Matrix.mul_sub,← Matrix.mul_assoc Eᵀ,e,Matrix.one_mul,add_sub_cancel_right]
  have g : Aᵀ*std m ℂ*R=N := by
    rw [show R= _ from rfl,Matrix.mul_sub,← Matrix.mul_assoc (Aᵀ*_),s,
      Matrix.zero_mul,← Matrix.mul_assoc,← Matrix.mul_assoc,
      Matrix.mul_assoc Aᵀ (std _ _),std_square,Matrix.mul_neg,Matrix.mul_one,
      Matrix.neg_mul,back_pair e,Matrix.neg_mul,Matrix.one_mul,zero_sub,neg_neg]
  exact ⟨(R,S),Prod.ext f (Prod.ext (congrArg (· - V*S) g |>.trans (add_sub_cancel_right Y (V*S))) rfl)⟩

def pack (A E : Tall m r ℂ) (G : Box r h) (P : Tall m r ℂ) : Slice m h :=
  let R := horiz A E P * G
  (R,Gᵀ*(Aᵀ*std m ℂ*R))

theorem sym_variation (P : Tall m r ℂ) : variation A P ↔ (Aᵀ*std m ℂ*P)ᵀ=Aᵀ*std m ℂ*P := by
  rw [variation,transpose_mul,transpose_mul,std_transpose,transpose_transpose,Matrix.neg_mul,
    Matrix.mul_neg,← Matrix.mul_assoc,neg_eq_iff_add_eq_zero]

theorem pack_mem (e : Eᵀ*A=1) (s : Aᵀ*std m ℂ*A=0) (v : KernelFrame K V G)
    (l : variation A P) (j : horiz A E P*K=0) : inspect A E V (pack A E G P)=0 := by
  let C := Aᵀ*std m ℂ*horiz A E P
  have c : Cᵀ=C := (sym_variation _).mp (horiz_motion s _ l)
  have k : Kᵀ*C=0 := by
    rw [← c,← transpose_mul,show C= _ from rfl,Matrix.mul_assoc _ (horiz _ _ _),j,Matrix.mul_zero,
      transpose_zero]
  rw [inspect_zero]
  change Eᵀ*(horiz A E P*G)=0 ∧ _ ∧ _
  refine ⟨by rw [← Matrix.mul_assoc,horiz_gauge e,Matrix.zero_mul],?_,?_⟩
  · change Aᵀ*std m ℂ*(horiz A E P*G) = V*(Gᵀ*(Aᵀ*std m ℂ*(horiz A E P*G)))
    rw [← Matrix.mul_assoc (Aᵀ*_),← Matrix.mul_assoc V Gᵀ,← Matrix.mul_assoc (V*Gᵀ),v.recover k]
  change (Gᵀ*(Aᵀ*std m ℂ*(horiz A E P*G)))ᵀ=Gᵀ*(Aᵀ*std m ℂ*(horiz A E P*G))
  rw [← Matrix.mul_assoc (Aᵀ*_)]
  change (Gᵀ*(C*G))ᵀ=_
  rw [transpose_mul,transpose_mul,transpose_transpose,c,Matrix.mul_assoc]

theorem unpack_mem (v : KernelFrame K V G) {x : Slice m h} (u : inspect A E V x=0) :
    variation A (x.1*Vᵀ) ∧ x.1*Vᵀ*K=0 ∧ pack A E G (x.1*Vᵀ)=x := by
  obtain ⟨l,g,j⟩ := inspect_zero.mp u
  refine ⟨?_,by rw [Matrix.mul_assoc,v.transpose,Matrix.mul_zero],?_⟩
  · rw [sym_variation,← Matrix.mul_assoc (Aᵀ*_),g,transpose_mul,transpose_mul,j,
      transpose_transpose,Matrix.mul_assoc]
  have e : horiz A E (x.1*Vᵀ)*G = x.1 := by
    rw [horiz,← Matrix.mul_assoc Eᵀ,l,Matrix.zero_mul,Matrix.mul_zero,sub_zero,
      Matrix.mul_assoc,v.back,Matrix.mul_one]
  simp only [pack,e,g,← Matrix.mul_assoc Gᵀ,v.left,Matrix.one_mul]

theorem pack_zero (e : Eᵀ*A=1) (v : KernelFrame K V G)
    (j : horiz A E P*K=0) : pack A E G P=0 ↔ ∃ D : Sq r ℂ, P=A*D := by
  constructor
  · intro b
    have f : horiz A E P*G=0 := congrArg Prod.fst b
    have g := v.expand j
    rw [f,Matrix.zero_mul,horiz] at g
    exact ⟨_,sub_eq_zero.mp g.symm⟩
  rintro ⟨D,rfl⟩
  simp only [pack,horiz_vert e,Matrix.zero_mul,Matrix.mul_zero,Prod.mk_zero_zero]

def project (A E B F : Tall m r ℂ) (G H : Box r h) :
    Dir m r →ₗ[ℂ] (Slice m h × Slice m h) where
  toFun x := (pack A E G (x.1.val*A),pack B F H (x.2.1.val*B))
  map_add' x y := by
    simp only [pack,horiz,Prod.fst_add,Prod.snd_add,Submodule.coe_add,
      Matrix.add_mul,Matrix.mul_add,add_sub_add_comm,Prod.mk_add_mk]
  map_smul' c x := by
    simp [pack,horiz,← smul_sub]

theorem project_gauge (e : Eᵀ*A=1) (f : Fᵀ*B=1)
    (v : KernelFrame K V G) (t : KernelFrame Kᵀ T H)
    {x : Dir m r} (z : speed A B K x=0) :
    project A E B F G H x=0 ↔ x ∈ trivialMotion A B K := by
  obtain ⟨j,k⟩ := speed_fixes e f z
  change (_,_) = ((0,0) : Slice m h × Slice m h) ↔ _
  rw [Prod.mk.injEq,pack_zero e v j,pack_zero f t k]
  constructor
  · rintro ⟨⟨M,g⟩,⟨N,w⟩⟩
    exact ⟨M,N,g,w,0,by rw [z,zero_smul]⟩
  rintro ⟨M,N,g,w,_⟩
  exact ⟨⟨M,g⟩,⟨N,w⟩⟩

end SP03.Series.Flags.Bridge
end
