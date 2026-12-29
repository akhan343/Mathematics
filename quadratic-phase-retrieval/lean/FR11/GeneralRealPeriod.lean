module

public import FR11.GeneralClifford

/-!
# Period-four correction to the Clifford dimension over the reals

A conjugate-linear symmetry of square minus one on a spectral projector
forces its rank to be even. This is proved by taking determinants after
factoring the projector through its range.
-/

@[expose] public section
noncomputable section

open Matrix Complex
open scoped ComplexConjugate

namespace FR11.Stability.Period

open Pauli

variable {d n k : ℕ}

abbrev bar {i j : ℕ} (P : Matrix (Fin i) (Fin j) ℂ) := P.map conj

theorem bar_mul {i j k : ℕ} (U : Matrix (Fin i) (Fin j) ℂ)
    (V : Matrix (Fin j) (Fin k) ℂ) : bar (U*V) = bar U * bar V := Matrix.map_mul

theorem bar_bar {i j : ℕ} (U : Matrix (Fin i) (Fin j) ℂ) : bar (bar U) = U := by
  ext
  simp [bar]

theorem factor {P : Mat d} (hp : P*P = P) :
    ∃ r : ℕ, ∃ U : Matrix (Fin d) (Fin r) ℂ, ∃ V : Matrix (Fin r) (Fin d) ℂ,
      U * V = P ∧ V * U = 1 := by
  let F := Matrix.toLin' P
  let W := LinearMap.range F
  let e := (Module.finBasis ℂ W).equivFun
  let U := W.subtype.comp e.symm.toLinearMap
  let V := e.toLinearMap.comp F.rangeRestrict
  have hf : F ∘ₗ F = F := by rw [← Matrix.toLin'_mul,hp]
  have hw (x : W) : F.rangeRestrict (W.subtype x) = x := by
    apply Subtype.ext
    change F x.val = x.val
    obtain ⟨y,hy⟩ := x.property
    rw [← hy]
    exact LinearMap.congr_fun hf y
  refine ⟨_,LinearMap.toMatrix' U,LinearMap.toMatrix' V,?_,?_⟩
  · apply Matrix.toLin'.injective
    rw [toLin'_mul,toLin'_toMatrix',toLin'_toMatrix']
    apply LinearMap.ext
    intro x
    change W.subtype (e.symm (e (F.rangeRestrict x))) = F x
    rw [LinearEquiv.symm_apply_apply]
    rfl
  · apply Matrix.toLin'.injective
    rw [toLin'_mul,toLin'_toMatrix',toLin'_toMatrix',toLin'_one]
    apply LinearMap.ext
    intro x
    change e (F.rangeRestrict (W.subtype (e.symm x))) = x
    rw [hw, LinearEquiv.apply_symm_apply]

theorem even_of_conjugate {M : Mat d} (h : M * bar M = -1) : 2 ∣ d := by
  have he := congrArg Matrix.det h
  have hc : det (bar M) = conj (det M) := (RingHom.map_det conj M).symm
  rw [det_mul,hc,mul_conj,det_neg,det_one,mul_one,Fintype.card_fin] at he
  rcases Nat.even_or_odd d with heven|hodd
  · exact even_iff_two_dvd.mp heven
  rw [hodd.neg_one_pow] at he
  have hh := congrArg Complex.re he
  simp only [ofReal_re,neg_re,one_re] at hh
  linarith [normSq_nonneg (det M)]

theorem even_trace {P T : Mat d} (hp : P*P = P)
    (ht : T*T = -1) (hr : bar T = T) (hc : T * bar P = P * T) :
    ∃ r : ℕ, trace P = (2 * r : ℂ) := by
  obtain ⟨q,U,V,hu,hv⟩ := factor hp
  let M := V * T * bar U
  have he : M * bar M = -1 := by
    unfold M
    rw [bar_mul,bar_mul,bar_bar,hr, Matrix.mul_assoc, Matrix.mul_assoc,
      ← Matrix.mul_assoc (bar U), ← Matrix.mul_assoc (bar U), ← bar_mul,hu,
      ← Matrix.mul_assoc T, ← Matrix.mul_assoc T,hc,Matrix.mul_assoc P,ht]
    simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_one, ← hu, Matrix.mul_assoc,
      hv, Matrix.mul_one]
  obtain ⟨r,heq⟩ := even_of_conjugate he
  refine ⟨r,?_⟩
  rw [← hu,trace_mul_comm,hv,trace_one,Fintype.card_fin,heq,Nat.cast_mul,Nat.cast_ofNat]

def twist (k : ℕ) (X : Mat d) := if k % 2 = 0 then X else -X

def sign (k : ℕ) (d : ℕ) : Mat d := if k % 4 < 2 then 1 else -1

theorem twist_neg (k : ℕ) (X : Mat d) : -(twist k X) = twist (k+1) X := by
  unfold twist
  split_ifs <;> first | rfl | exact neg_neg _ | omega

theorem sign_succ (k : ℕ) : twist k (sign k d) = sign (k+1) d := by
  unfold twist sign
  split_ifs <;> first | rfl | exact neg_neg _ | omega

theorem bar_half {X Y : Mat d} (hx : bar X = X) (hy : bar Y = Y) :
    bar (halfProjector (I • (X*Y))) = halfProjector (-(I • (X*Y))) := by
  have hb : bar (X*Y) = X*Y := by rw [bar_mul,hx,hy]
  ext i j
  have h : conj ((X*Y) i j) = (X*Y) i j := congrArg (fun M => M i j) hb
  have h2 : conj (2 : ℂ) = 2 := by rw [← one_add_one_eq_two,map_add,map_one]
  simp only [bar,halfProjector,Matrix.map_apply,Matrix.smul_apply,smul_eq_mul,
    Matrix.add_apply,Matrix.neg_apply,map_mul,map_div₀,map_add,map_one,h2,h,conj_I,neg_mul]
  simp [Matrix.one_apply,apply_ite conj]

theorem shift {X Y T P : Mat d} (hx : X*X = 1) (ha : X*Y = -(Y*X))
    (hX : bar X = X) (hY : bar Y = Y) (ht : T*bar P = P*T)
    (hc : T*(X*Y) = X*Y*T) (hp : X*P = P*X) :
    (X*T)*bar (halfProjector (I • (X*Y))*P) =
      (halfProjector (I • (X*Y))*P)*(X*T) := by
  let J := I • (X*Y)
  have h1 : X*J = -(J*X) := by
    unfold J
    rw [Matrix.mul_smul,Matrix.smul_mul,← mul_assoc,hx,one_mul,ha,neg_mul,
      mul_assoc,hx,mul_one,smul_neg,neg_neg]
  have h2 : T*J = J*T := by
    unfold J
    rw [Matrix.mul_smul,hc,Matrix.smul_mul]
  have h3 : X * halfProjector (-J) = halfProjector J * X := by
    rw [halfProjector,halfProjector,Matrix.mul_smul,Matrix.smul_mul,mul_add,
      add_mul,mul_one,one_mul,mul_neg,h1,neg_neg]
  rw [bar_mul,bar_half hX hY]
  change X*T*(halfProjector (-J)*bar P) = halfProjector J*P*(X*T)
  have hc' : T * (-J) = (-J) * T := by rw [mul_neg,neg_mul,h2]
  rw [← mul_assoc,mul_assoc X,half_comm hc',← mul_assoc,h3,mul_assoc _ T,ht,
    mul_assoc,← mul_assoc X,hp,mul_assoc, mul_assoc]

structure Reduction (G : Family ℂ d n) (k : ℕ) (P T : Mat d) : Prop where
  idem : P*P = P
  tr : 2^k * trace P = (d : ℂ)
  realT : bar T = T
  trans : T * bar P = P * T
  sq : T*T = sign k d
  proj : ∀ U : Mat d, (∀ i, U * G i = -(G i * U)) → U * P = P * U
  flip : ∀ U : Mat d, (∀ i, U * G i = -(G i * U)) → U * T = twist k (T * U)

theorem next_square {X T : Mat d} (hx : X*X = 1) (hs : T*T = sign k d)
    (ht : X*T = twist k (T*X)) : X*T*(X*T) = sign (k+1) d := by
  rw [← sign_succ]
  unfold twist at ht ⊢
  split at ht <;> rename_i h
  · rw [ite_eq_left h, ← mul_assoc, mul_assoc X T, ← ht, ← mul_assoc,hx,one_mul,hs]
  · have he : T*X = -(X*T) := by rw [ht,neg_neg]
    rw [ite_eq_right h,← mul_assoc,mul_assoc X T,he,mul_neg,neg_mul,← mul_assoc,hx,one_mul,hs]

theorem next_flip {X T U : Mat d} (hu : U*X = -(X*U)) (ht : U*T = twist k (T*U)) :
    U*(X*T) = twist (k+1) (X*T*U) := by
  rw [← twist_neg,← mul_assoc,hu,neg_mul,mul_assoc,ht,mul_assoc]
  unfold twist
  split <;> simp

theorem reduce {G : Family ℂ d n} (hg : Involutions G) (hr : ∀ i, bar (G i) = G i)
    (k : ℕ) (hn : 2*k ≤ n) :
    ∃ P T : Mat d, Reduction G k P T := by
  induction k generalizing n with
  | zero =>
    have hb : bar (1 : Mat d) = 1 := Matrix.map_one _ (map_zero _) (map_one _)
    exact ⟨1,1,one_mul _,by simp,hb,by rw [hb],one_mul _,
      fun U _ => by rw [mul_one,one_mul],fun U _ => by simp [twist]⟩
  | succ k ih =>
    match n with
    | 0 | 1 => omega
    | n+2 =>
      let F : Family ℂ d n := fun i => G i.succ.succ
      have hf : Involutions F :=
        ⟨fun i => hg.squares _,fun i j h => hg.anti _ _ (by simpa using h)⟩
      obtain ⟨P,T,h⟩ := ih hf (fun i => hr _) (by omega)
      let X := G 0
      let Y := G 1
      have hX : ∀ i, X*F i = -(F i * X) := fun i =>
        hg.anti _ _ (Ne.symm (Fin.succ_ne_zero _))
      have hY : ∀ i, Y*F i = -(F i * Y) := fun i =>
        hg.anti _ _ (by simp [Fin.ext_iff])
      have hx : X*X = 1 := hg.squares _
      have hy : Y*Y = 1 := hg.squares _
      have ha : X*Y = -(Y*X) := hg.anti _ _ (by simp)
      have he := pair_projector hx hy ha h.idem (h.proj X hX) (h.proj Y hY)
      have hc : T * (X*Y) = X*Y*T := by
        have h1 := h.flip X hX
        have h2 := h.flip Y hY
        unfold twist at h1 h2
        split at h1 <;> rename_i h3
        · rw [ite_eq_left h3] at h2
          rw [← mul_assoc,← h1,mul_assoc,← h2,mul_assoc]
        · rw [ite_eq_right h3] at h2
          exact double_neg (neg_eq_iff_eq_neg.mp h1.symm) (neg_eq_iff_eq_neg.mp h2.symm)
      refine ⟨halfProjector (I • (X*Y))*P,X*T,he.1,?_,?_,
        shift hx ha (hr _) (hr _) h.trans hc (h.proj X hX),
        next_square hx h.sq (h.flip X hX),?_,?_⟩
      · rw [pow_succ,mul_assoc,he.2,h.tr]
      · rw [bar_mul,h.realT]
        exact congrArg (· * T) (hr 0)
      · intro U hu
        have hh : U * (I • (X*Y)) = (I • (X*Y)) * U := by
          rw [Matrix.mul_smul,Matrix.smul_mul]
          exact congrArg (I • ·) (double_neg (hu 0) (hu 1))
        rw [← mul_assoc,half_comm hh,mul_assoc,h.proj U (fun i => hu _),mul_assoc]
      · intro U hu
        exact next_flip (hu 0) (h.flip U (fun i => hu _))

theorem divisibility {P T : Mat d} (hp : P*P = P) (ht : T*T = -1)
    (hr : bar T = T) (hc : T * bar P = P*T) (he : 2^k * trace P = (d : ℂ)) :
    2^(k+1) ∣ d := by
  obtain ⟨r,hs⟩ := even_trace hp ht hr hc
  refine ⟨r, Nat.cast_injective (R := ℂ) ?_⟩
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,pow_succ,mul_assoc,← hs,he]

theorem real_divisor_first {G : Family ℂ d n} (hg : Involutions G) (hr : ∀ i, bar (G i) = G i)
    (k : ℕ) (hn : 2*k ≤ n) (hk : 2 ≤ k % 4) : 2^(k+1) ∣ d := by
  obtain ⟨P,T,h⟩ := reduce hg hr k hn
  exact divisibility h.idem (h.sq.trans (ite_eq_right (not_lt.mpr hk))) h.realT h.trans h.tr

theorem real_divisor_second {G : Family ℂ d n} (hg : Involutions G) (hr : ∀ i, bar (G i) = G i)
    (k : ℕ) (hn : 2*k < n) (hk : k % 4 = 1) : 2^(k+1) ∣ d := by
  let F : Family ℂ d (2*k) := fun i => G (i.castLE hn.le)
  let j : Fin n := ⟨2*k,hn⟩
  have hf : Involutions F := ⟨fun i => hg.squares _,fun i l h => hg.anti _ _ (by simpa using h)⟩
  obtain ⟨P,T,h⟩ := reduce hf (fun i => hr _) k le_rfl
  have hx : ∀ i, G j * F i = -(F i * G j) := fun i =>
    hg.anti _ _ (by simp [Fin.ext_iff,j];omega)
  have he := next_square (hg.squares j) h.sq (h.flip _ hx)
  rw [sign,ite_eq_right (by omega)] at he
  refine divisibility h.idem he (by rw [bar_mul,hr,h.realT]) ?_ h.tr
  rw [mul_assoc,h.trans,← mul_assoc,h.proj _ hx,mul_assoc]

/-- Maximum size of a real symmetric Clifford family in a positive
dimension whose exponent of two is k. -/
def size (k : ℕ) : ℕ :=
  if k%4 = 0 then 2*k + 1 else if k%4 = 1 then 2*k else 2*k-1

theorem bound {G : Family ℂ d n} (hg : Involutions G) (hr : ∀ i, bar (G i) = G i)
    (hd : 0 < d) : n ≤ size (d.factorization 2) := by
  let k := d.factorization 2
  have hu : n/2 ≤ k :=
    (Nat.prime_two.pow_dvd_iff_le_factorization hd.ne').mp (hg.divisor (n/2) (by omega))
  have he : ¬ 2^(k+1) ∣ d := fun h => Nat.not_succ_le_self k
    ((Nat.prime_two.pow_dvd_iff_le_factorization hd.ne').mp h)
  change n ≤ size k
  unfold size
  split
  · omega
  split
  · by_contra! h
    exact he (real_divisor_second hg hr k h (by omega))
  · by_contra! h
    exact he (real_divisor_first hg hr k (by omega) (by omega))

end FR11.Stability.Period
