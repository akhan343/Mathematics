module
public import SP03.ThreeInfinity
public import SP03.FlagRadial

/-! A common infinitesimal scaling for two operators with zero mixed products and equal squares. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Ray
open Matrix Gauge.Plane.Pole

variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem projector {K N : Submodule ℂ V} (h : Disjoint K N) :
    ∃ P : Module.End ℂ V, (∀ x, P x ∈ K) ∧ (∀ x ∈ K, P x=x) ∧ ∀ x ∈ N, P x=0 := by
  let f := N.mkQ.comp K.subtype
  have e : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro x a
    exact Subtype.ext (Submodule.disjoint_def.mp h x.val x.property
      ((Submodule.Quotient.mk_eq_zero N).mp a))
  obtain ⟨g,t⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr e)
  refine ⟨K.subtype.comp (g.comp N.mkQ),fun x => (g (N.mkQ x)).property,?_,?_⟩
  · intro x b
    exact congrArg Subtype.val (DFunLike.congr_fun t ⟨x,b⟩)
  · intro x b
    have u : N.mkQ x=0 := (Submodule.Quotient.mk_eq_zero N).mpr b
    simp [u]

theorem grade (T S : Module.End ℂ V) (a : ∀ x, T (S x)=0) (b : ∀ x, S (T x)=0)
    (c : ∀ x, T (T x)=S (S x)) :
    ∃ H : Module.End ℂ V, (∀ x, H (T x)-T (H x)=T x) ∧
      (∀ x, H (S x)-S (H x)=S x) := by
  let U := LinearMap.ker (T.comp T)
  obtain ⟨C,e⟩ := U.exists_isCompl
  let E := C.projection U e.symm
  let K := LinearMap.ker T ⊓ LinearMap.ker S
  have d : Disjoint K (C.map T ⊔ C.map S) := by
    rw [Submodule.disjoint_def]
    intro v hv hn
    obtain ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hn
    have u : T (T x + S y)=0 := hv.1
    have w : S (T x + S y)=0 := hv.2
    rw [map_add,a,add_zero] at u
    rw [map_add,b,zero_add,← c] at w
    rw [Submodule.disjoint_def.mp e.disjoint x u hx,
      Submodule.disjoint_def.mp e.disjoint y w hy,map_zero,map_zero,add_zero]
  obtain ⟨P,h,k,t⟩ := projector d
  have ev (x : V) : E x ∈ C := Submodule.projection_apply_mem e.symm x
  have cut (x : V) : T (T (x - E x))=0 := Submodule.sub_projection_mem e.symm x
  have et (x : V) : E (T x)=0 := by
    apply Submodule.projection_apply_of_mem_right
    change T (T (T x))=0
    rw [c (T x),b,map_zero]
  have es (x : V) : E (S x)=0 := by
    apply Submodule.projection_apply_of_mem_right
    change T (T (S x))=0
    rw [a,map_zero]
  refine ⟨P-E,?_,?_⟩
  · intro x
    have p : P (T (x-E x))=T (x-E x) := k _ ⟨cut x,b _⟩
    have u : P (T (E x))=0 := t _ (le_sup_left (a:=C.map T) (b:=C.map S) (show T (E x) ∈ C.map T from ⟨_,ev x,rfl⟩))
    have q : T (P x)=0 := (h x).1
    rw [map_sub,map_sub,u,sub_zero] at p
    rw [LinearMap.sub_apply,LinearMap.sub_apply,et,map_sub,q,p]
    abel
  · intro x
    have p : P (S (x-E x))=S (x-E x) := k _ ⟨a _,(c _).symm.trans (cut x)⟩
    have u : P (S (E x))=0 := t _ (le_sup_right (a:=C.map T) (b:=C.map S) (show S (E x) ∈ C.map S from ⟨_,ev x,rfl⟩))
    have q : S (P x)=0 := (h x).2
    rw [map_sub,map_sub,u,sub_zero] at p
    rw [LinearMap.sub_apply,LinearMap.sub_apply,es,map_sub,q,p]
    abel


variable {ι : Type} [Fintype ι]
abbrev Big (ι : Type) := Matrix ι ι ℂ

theorem grade_matrix [DecidableEq ι] (T S : Big ι) (a : T*S=0) (b : S*T=0) (c : T*T=S*S) :
    ∃ H : Big ι, H*T-T*H=T ∧ H*S-S*H=S := by
  have x : T.toLin'.comp S.toLin'=0 := by rw [← toLin'_mul,a,map_zero]
  have y : S.toLin'.comp T.toLin'=0 := by rw [← toLin'_mul,b,map_zero]
  have z : T.toLin'.comp T.toLin'=S.toLin'.comp S.toLin' := by rw [← toLin'_mul,← toLin'_mul,c]
  obtain ⟨H,p,q⟩ := grade T.toLin' S.toLin' (DFunLike.congr_fun x) (DFunLike.congr_fun y)
    (DFunLike.congr_fun z)
  refine ⟨toLin'.symm H,?_,?_⟩ <;> apply Matrix.toLin'.injective <;>
    rw [map_sub,toLin'_mul,toLin'_mul,LinearEquiv.apply_symm_apply]
  · exact LinearMap.ext p
  · exact LinearMap.ext q

theorem trace_grade {T H : Big ι} (a : H*T-T*H=T) (B : Big ι) :
    (H*(T*B-B*T)).trace = (T*B).trace := by
  have k := congrArg Matrix.trace (congrArg (· * B) a)
  rw [Matrix.sub_mul,trace_sub,Matrix.mul_assoc T,Matrix.trace_mul_comm T] at k
  rw [Matrix.mul_sub,trace_sub,← Matrix.mul_assoc,← Matrix.mul_assoc]
  exact k

variable [DecidableEq ι]
theorem rotate_mul {J : Big ι} (j : J*J= -1) (T B : Big ι) :
    J*T*J*(J*B*J) = -(J*(T*B)*J) := by
  simp only [Matrix.mul_assoc,← Matrix.mul_assoc J J,j,Matrix.neg_mul,Matrix.one_mul,
    Matrix.mul_neg]

theorem weight_zero {J T B : Big ι} (j : J*J= -1) (t : T*J*T=0)
    (s : (T*T)*J=J*(T*T)) (u : (T*B-B*T)*J= -(J*(T*B-B*T))) :
    (T*B).trace=0 := by
  have a : T*(J*T*J)=0 := by rw [← Matrix.mul_assoc,← Matrix.mul_assoc,t,zero_mul]
  have b : J*T*J*T=0 := by rw [Matrix.mul_assoc J T,Matrix.mul_assoc J,t,mul_zero]
  have c : T*T=J*T*J*(J*T*J) := by
    rw [rotate_mul j,← s,Matrix.mul_assoc,j,Matrix.mul_neg,mul_one,neg_neg]
  obtain ⟨H,w,v⟩ := grade_matrix T (J*T*J) a b c
  have e := trace_grade v (J*B*J)
  have g : J*T*J*(J*B*J) - J*B*J*(J*T*J)= -(T*B-B*T) := by
    rw [rotate_mul j,rotate_mul j,show ∀ A B : Big ι, -A - -B = -(A-B) by intros; abel,← Matrix.sub_mul,← Matrix.mul_sub,
      Matrix.mul_assoc,u,Matrix.mul_neg,← Matrix.mul_assoc,j,Matrix.neg_mul,one_mul,neg_neg]
  rw [g,Matrix.mul_neg,trace_neg,trace_grade w,rotate_mul j,trace_neg,trace_mul_comm (J*(T*B)) J,
    ← Matrix.mul_assoc,j,Matrix.neg_mul,one_mul,trace_neg,neg_neg] at e
  exact add_self_eq_zero.mp (neg_eq_iff_add_eq_zero.mp e)

end SP03.Series.Ray
end
