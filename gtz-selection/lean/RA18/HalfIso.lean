module
public import RA18.HalfDefs
@[expose] public section

/-! The paired two-layer construction at exactly half rank. -/
open Matrix Finset
noncomputable section
namespace RA18.Half

private theorem gram_eq {ι : Type} [Fintype ι] {D : ℕ} (A : Frame ι D)
    (h : ∀ x, (A *ᵥ x) ⬝ᵥ (A *ᵥ x) = x ⬝ᵥ x) : ortho A := by
  have hxy (x y) : (A *ᵥ x) ⬝ᵥ (A *ᵥ y) = x ⬝ᵥ y := by
    have he := h (x+y)
    rw [mulVec_add,add_dotProduct,dotProduct_add,dotProduct_add,h,h,
      dotProduct_comm (A *ᵥ y) (A *ᵥ x),add_dotProduct,dotProduct_add,dotProduct_add,
      dotProduct_comm y x] at he
    linarith
  ext i j
  have he := hxy (Pi.single j 1) (Pi.single i 1)
  rw [dotProduct_mulVec,← mulVec_transpose,mulVec_mulVec] at he
  simp [mulVec_single,Matrix.one_apply,Pi.single_apply] at he ⊢
  exact he

variable {M N k : ℕ} {a d : ℝ}

private lemma balance {g : Fin M → Fin N} {c : Fin M → ℝ} (h : groups c g d)
    (y : Fin N → ℝ) : ∑ i, (c i * y (g i))^2 = d^2 * (y ⬝ᵥ y) := by
  rw [← sum_fiberwise_of_maps_to (g := g) (t := univ) (fun i _ => mem_univ _),dotProduct,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [← h j,sum_mul]
  exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2,mul_pow,sq (y j)]

private lemma pair (x y : ℝ) : ∑ b : Bool, (x+sgn b*y)^2 = 2*(x^2+y^2) := by
  simp [sgn]
  ring

private abbrev Domain (M N k : ℕ) := Fin (M-k) ⊕ Fin N ⊕ Fin N ⊕ Fin k
private abbrev Labels (M N : ℕ) := (Fin M × Bool) ⊕ Aux N

private def join (x : Fin (M-k) → ℝ) (y z : Fin N → ℝ) (w : Fin k → ℝ) :
    Domain M N k → ℝ := Sum.elim x (Sum.elim y (Sum.elim z w))

private lemma join_dot (x x' : Fin (M-k) → ℝ) (y z y' z' : Fin N → ℝ) (w w' : Fin k → ℝ) :
    join (M:=M) x y z w ⬝ᵥ join (M:=M) x' y' z' w' =
      x ⬝ᵥ x' + y ⬝ᵥ y' + z ⬝ᵥ z' + w ⬝ᵥ w' := by
  simp [join,dotProduct,Fintype.sum_sum_type,add_assoc]

private lemma cases_join (u : Domain M N k → ℝ) :
    ∃ x y z w, u = join (M:=M) (k:=k) (N:=N) x y z w := by
  refine ⟨fun i => u (.inl i),fun i => u (.inr (.inl i)),
    fun i => u (.inr (.inr (.inl i))),fun i => u (.inr (.inr (.inr i))),?_⟩
  funext p
  rcases p with i|i|i|i <;> rfl

private def layer (V : Frame (Fin M) (M-k)) (W : Frame (Fin N) k)
    (a d : ℝ) (c : Fin M → ℝ) (g : Fin M → Fin N) : Labels M N → Domain M N k → ℝ
  | .inl (i,b) => join (M:=M) (V i) (Pi.single (g i) (sgn b*c i)) 0 0
  | .inr (.inl j,b) => join (M:=M) 0 (Pi.single j a) (Pi.single j (sgn b*d)) 0
  | .inr (.inr j,b) => join (M:=M) 0 0 (Pi.single j a) (sgn b • W j)

private lemma inl_eval (V : Frame (Fin M) (M-k)) (W : Frame (Fin N) k)
    (c : Fin M → ℝ) (g : Fin M → Fin N)
    (x : Fin (M-k) → ℝ) (y z : Fin N → ℝ) (w : Fin k → ℝ) (p : Fin M × Bool) :
    layer V W a d c g (.inl p) ⬝ᵥ join (M:=M) x y z w = main c g (V *ᵥ x) y p := by
  rcases p with ⟨i,b⟩
  simp [layer,join_dot,single_dotProduct,main,mulVec]

private lemma inr_eval (V : Frame (Fin M) (M-k)) (W : Frame (Fin N) k)
    (c : Fin M → ℝ) (g : Fin M → Fin N)
    (x : Fin (M-k) → ℝ) (y z : Fin N → ℝ) (w : Fin k → ℝ) (p : Aux N) :
    layer V W a d c g (.inr p) ⬝ᵥ join (M:=M) x y z w = aux W a d y z w p := by
  rcases p with ⟨j|j,b⟩ <;>
    simp [layer,join_dot,single_dotProduct,aux,mulVec,smul_dotProduct]

private lemma row_unit (U : Frame (Fin M) k) (V : Frame (Fin M) (M-k))
    (hv : V * Vᵀ = 1 - U * Uᵀ) (W : Frame (Fin N) k)
    (hw' : ∀ j, (W * Wᵀ) j j = d^2) (had : a^2 + d^2 = 1)
    (c : Fin M → ℝ) (hc : ∀ i, (U * Uᵀ) i i = (c i)^2)
    (g : Fin M → Fin N) (p : Labels M N) :
    layer V W a d c g p ⬝ᵥ layer V W a d c g p = 1 := by
  have hv' (i) : V i ⬝ᵥ V i = 1 - (c i)^2 := by
    change (V * Vᵀ) i i = _
    rw [hv,Matrix.sub_apply,Matrix.one_apply_eq,hc]
  have hw'' (j) : W j ⬝ᵥ W j = d^2 := hw' j
  rcases p with ⟨i,b⟩|⟨j|j,b⟩ <;> cases b <;>
    simp [layer,join_dot,sgn,hv',hw''] <;>
    linarith

private lemma layer_energy (V : Frame (Fin M) (M-k)) (hv : ortho V)
    (W : Frame (Fin N) k) (hw : ortho W) (had : a^2+d^2 = 1)
    (c : Fin M → ℝ) (g : Fin M → Fin N) (hg : groups c g d)
    (u : Domain M N k → ℝ) :
    ∑ p, (layer V W a d c g p ⬝ᵥ u)^2 = 2*(u ⬝ᵥ u) := by
  obtain ⟨x,y,z,w,rfl⟩ := cases_join u
  rw [join_dot,Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_prod_type,
    Fintype.sum_sum_type]
  have he (t : Fin N → ℝ) (b : ℝ) : ∑ i, (b * t i)^2 = b^2 * (t ⬝ᵥ t) := by
    simp only [mul_pow,dotProduct,← sq,mul_sum]
  have hm (i : Fin M) : ∑ b : Bool, (main c g (V *ᵥ x) y (i,b))^2 =
      2 * (((V *ᵥ x) i)^2 + (c i * y (g i))^2) := by
    simpa only [main,mul_assoc] using pair ((V *ᵥ x) i) (c i * y (g i))
  have hp (j : Fin N) : ∑ b : Bool, (aux W a d y z w (.inl j,b))^2 =
      2 * ((a*y j)^2 + (d*z j)^2) := by
    simpa only [aux,Sum.elim_inl,mul_assoc] using pair (a*y j) (d*z j)
  have hq (j : Fin N) : ∑ b : Bool, (aux W a d y z w (.inr j,b))^2 =
      2 * ((a*z j)^2 + ((W *ᵥ w) j)^2) := pair (a*z j) ((W *ᵥ w) j)
  have hu (X : Type) [Fintype X] (v : X → ℝ) : ∑ i, (v i)^2 = v ⬝ᵥ v := by
    simp only [dotProduct,sq]
  simp only [inl_eval,inr_eval,hm,hp,hq,← mul_sum,sum_add_distrib]
  rw [balance hg,he y,he z,he z,hu _ (V *ᵥ x),hu _ (W *ᵥ w),norm_eq hv,norm_eq hw]
  linarith [congrArg (fun t => t*(y ⬝ᵥ y)) had,congrArg (fun t => t*(z ⬝ᵥ z)) had]

/-- Transport a row family of squared norm one and Gram matrix 2I
to the indexing and normalization of the exact-half assertion. -/
private lemma select_rows {ι κ : Type} [Fintype ι] [Fintype κ] {D : ℕ} {B : ℝ}
    (h : FlatAt D B) (hι : Fintype.card ι = 2*D) (hκ : Fintype.card κ = D)
    (A : ι → κ → ℝ) (hu : ∀ i, A i ⬝ᵥ A i = 1)
    (he : ∀ x, ∑ i, (A i ⬝ᵥ x)^2 = 2*(x ⬝ᵥ x)) :
    ∃ R : Finset ι, R.card = D ∧ ∀ x, x ⬝ᵥ x ≤ B * ∑ i ∈ R, (A i ⬝ᵥ x)^2 := by
  let e : Fin (2*D) ≃ ι := Fintype.equivOfCardEq (by simp [hι])
  let f : Fin D ≃ κ := Fintype.equivOfCardEq (by simp [hκ])
  let V : Frame (Fin (2*D)) D := Matrix.of fun i j => A (e i) (f j) / Real.sqrt 2
  have heval (x : Fin D → ℝ) (i : Fin (2*D)) :
      ((V *ᵥ x) i)^2 = (A (e i) ⬝ᵥ (x ∘ f.symm))^2 / 2 := by
    have h0 : (V *ᵥ x) i = (A (e i) ⬝ᵥ (x ∘ f.symm)) / Real.sqrt 2 := by
      rw [dotProduct,← f.sum_comp (fun j => A (e i) j * (x ∘ f.symm) j),sum_div]
      simp only [mulVec,dotProduct,V,of_apply,div_mul_eq_mul_div,Function.comp_apply,
        Equiv.symm_apply_apply]
    rw [h0,div_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have hs (x : Fin D → ℝ) : (x ∘ f.symm) ⬝ᵥ (x ∘ f.symm) = x ⬝ᵥ x :=
    f.symm.sum_comp (fun j => x j * x j)
  have hv : ortho V := by
    apply gram_eq
    intro x
    rw [dotProduct]
    simp only [← sq,heval,← sum_div]
    rw [e.sum_comp (fun i => (A i ⬝ᵥ (x ∘ f.symm))^2),he,hs]
    ring
  have hv' (i) : (V * Vᵀ) i i = 1/2 := by
    simp only [Matrix.mul_apply,transpose_apply,V,of_apply,← sq,div_pow,
      Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),← sum_div]
    rw [f.sum_comp (fun j => (A (e i) j)^2)]
    exact congrArg (fun u : ℝ => u / 2) (by simpa only [sq,dotProduct] using hu (e i))
  obtain ⟨F,hF⟩ := h V hv hv'
  refine ⟨univ.map (F.trans e.toEmbedding),by simp,fun x => ?_⟩
  have h0 : x ⬝ᵥ x = (x ∘ f) ⬝ᵥ (x ∘ f) := (f.sum_comp (fun j => x j * x j)).symm
  have h1 := hF (x ∘ f)
  rw [← h0] at h1
  have he' (j) : ((rows V F *ᵥ (x ∘ f)) j)^2 = (A (e (F j)) ⬝ᵥ x)^2 / 2 := by
    change ((V *ᵥ (x ∘ f)) (F j))^2 = _
    simpa only [Function.comp_assoc,Equiv.self_comp_symm,Function.comp_id] using
      heval (x ∘ f) (F j)
  refine h1.trans_eq ?_
  rw [dotProduct,sum_map]
  simp only [← sq,he',← sum_div,Function.Embedding.trans_apply,Equiv.coe_toEmbedding]
  ring

/-- A bound on every flat rank-D isometry with 2D rows applies to the
two auxiliary layers and the principal paired rows on the kernel of Uᵀ. -/
theorem iso {M N k : ℕ} {B a d : ℝ} (h : FlatAt (M+2*N) B) (hk : k ≤ M)
    (U : Frame (Fin M) k) (ho : ortho U)
    (W : Frame (Fin N) k) (hw : ortho W) (hw' : ∀ j, (W * Wᵀ) j j = d^2)
    (had : a^2 + d^2 = 1) (c : Fin M → ℝ) (hc : ∀ i, (U * Uᵀ) i i = (c i)^2)
    (g : Fin M → Fin N) (hg : groups c g d) :
    ∃ (S : Finset (Fin M × Bool)) (T : Finset (Aux N)), S.card + T.card = M+2*N ∧
      ∀ x y z w, Uᵀ *ᵥ x = 0 →
        x ⬝ᵥ x + y ⬝ᵥ y + z ⬝ᵥ z + w ⬝ᵥ w ≤ B *
          ((∑ p ∈ S, (main c g x y p)^2) + ∑ p ∈ T, (aux W a d y z w p)^2) := by
  obtain ⟨V,hv,hv',_⟩ := RA18.Uniform.other U ho hk
  have hl : Fintype.card (Labels M N) = 2*(M+2*N) := by
    simp [Labels,Aux,Fintype.card_prod]
    omega
  have hm : Fintype.card (Domain M N k) = M+2*N := by
    simp [Domain]
    omega
  obtain ⟨R,hR,hr⟩ := select_rows h hl hm (layer V W a d c g)
    (row_unit U V hv' W hw' had c hc g) (layer_energy V hv W hw had c g hg)
  refine ⟨R.toLeft,R.toRight,card_toLeft_add_card_toRight.trans hR,?_⟩
  intro x y z w hx
  have hp : V *ᵥ (Vᵀ *ᵥ x) = x := by
    rw [mulVec_mulVec,hv',sub_mulVec,one_mulVec,← mulVec_mulVec,hx,mulVec_zero,sub_zero]
  have he : (Vᵀ *ᵥ x) ⬝ᵥ (Vᵀ *ᵥ x) = x ⬝ᵥ x := by
    rw [← norm_eq hv,hp]
  specialize hr (join (M:=M) (Vᵀ *ᵥ x) y z w)
  rw [join_dot,he,← toLeft_disjSum_toRight (u:=R),sum_disjSum] at hr
  simpa only [inl_eval,inr_eval,hp] using hr

#print axioms iso

end RA18.Half
