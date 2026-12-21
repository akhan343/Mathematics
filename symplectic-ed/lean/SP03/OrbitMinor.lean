module
public import SP03.OrbitBudget

/-! A nonzero minor of filtered relations bounds a filtered piece, including at nonreduced fibers. -/
@[expose] public section
noncomputable section
namespace SP03.Series.Gauge.Plane.Pole.Compress
open Matrix PrimeLift PrimeFiber MvPolynomial Module
variable {m : ℕ} {K : Type} [Field K]

open Window SP03.Certificate Submodule

theorem transpose_equations {R : Type} [CommRing R] {U Y : Mat m R}
    (two : IsUnit (2:R)) (h : eqs U Y=0) : eqs Uᵀ Yᵀ=0 := by
  obtain ⟨s,g⟩ := split two h
  have a := back s
  let P := (U-Y)ᵀ*Y*J₀ m R
  have b : Y*P*Yᵀ=Y*(U-Y)ᵀ*J₀ m R := by
    simp only [P,Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Y (J₀ m R) Yᵀ,a]
  have k : (Y*P*Yᵀ)ᵀ= -(Y*P*Yᵀ) := by
    rw [transpose_mul,transpose_transpose,transpose_mul,show Pᵀ= -P from g,
      Matrix.neg_mul,Matrix.mul_neg,← Matrix.mul_assoc Y P]
  rw [b,transpose_mul,transpose_mul,transpose_transpose,jtr,Matrix.neg_mul,neg_inj] at k
  have z : (U-Y)*Yᵀ*J₀ m R=J₀ m R*(Y*(U-Y)ᵀ) := by
    have t := congrArg (fun M => J₀ m R*M*J₀ m R) k
    rw [← Matrix.mul_assoc,jsq,Matrix.neg_mul,Matrix.one_mul,
      Matrix.neg_mul,Matrix.mul_assoc (J₀ m R) _ (J₀ m R),Matrix.mul_assoc (Y*(U-Y)ᵀ),
      jsq,Matrix.mul_neg,Matrix.mul_one,Matrix.mul_neg] at t
    exact neg_inj.mp t
  unfold eqs
  change Yᵀᵀ*J₀ m R*Yᵀ-J₀ m R+_ = 0
  simp only [transpose_transpose,a,sub_self,zero_add,← transpose_sub]
  change (U-Y)*Yᵀ*J₀ m R+((U-Y)*Yᵀ*J₀ m R)ᵀ=0
  rw [transpose_mul,jtr,transpose_mul,transpose_transpose,Matrix.neg_mul,z,add_neg_cancel]

variable {σ A B : Type} [CommRing A] [CommRing B] {r d : ℕ}

def selected (v : Fin r → MvPolynomial σ A) (u : Fin r → σ →₀ ℕ) :=
  Matrix.of (fun i j => (v j).coeff (u i))

theorem independent_minor {v : Fin r → MvPolynomial σ A} {u : Fin r → σ →₀ ℕ}
    (f : A →+* K) (inj : Function.Injective f) (g : A →+* B)
    (nz : g (selected v u).det ≠ 0) :
    LinearIndependent K (fun j => MvPolynomial.map f (v j)) := by
  have dn : (f.mapMatrix (selected v u)).det ≠ 0 := by
    rw [← RingHom.map_det]
    exact (map_ne_zero_iff f inj).mpr fun h => nz (by rw [h,map_zero])
  have w := Matrix.linearIndependent_cols_of_det_ne_zero dn
  rw [Fintype.linearIndependent_iff] at w ⊢
  intro c h
  apply w
  ext i
  have k := congrArg (fun p : MvPolynomial σ K => p.coeff (u i)) h
  simpa only [MvPolynomial.coeff_sum,AddMonoidAlgebra.coeff_smul,Finsupp.smul_apply,MvPolynomial.coeff_map,
    AddMonoidAlgebra.coeff_zero,Finsupp.zero_apply,Finset.sum_apply,
    Pi.smul_apply,Pi.zero_apply,Matrix.col_apply,RingHom.mapMatrix_apply,
    Matrix.map_apply,selected,Matrix.of_apply] using k

namespace Chart
variable (t : Chart (sparse m))

theorem relations_bound (v : Fin r → Small m (Coeff m)) (a : LinearIndependent (Coeff m) v)
    (w : ∀ j, v j ∈ words (Reduced m) (Coeff m) d) (z : ∀ j, v j ∈ t.reducedIdeal) :
    finrank (Coeff m) (t.through d)+r ≤ (2*m*m+d).choose d := by
  let V := words (Reduced m) (Coeff m) d
  let : Module.Finite (Coeff m) V := Module.Finite.iff_fg.mpr (fg_words _)
  let f := (SP03.Certificate.proj t.rows).toLinearMap
  let l := f.comp V.subtype
  have b : l.range=t.through d := by rw [LinearMap.range_comp,Submodule.range_subtype]; rfl
  have k := l.finrank_range_add_finrank_ker
  rw [b] at k
  let y : Fin r → l.ker := fun i => ⟨⟨v i,w i⟩,Ideal.Quotient.eq_zero_iff_mem.mpr (z i)⟩
  have e : LinearIndependent (Coeff m) y :=
    LinearIndependent.of_comp (V.subtype.comp (LinearMap.ker l).subtype) (v:=y) a
  have j := e.fintype_card_le_finrank
  rw [Fintype.card_fin] at j
  have q : finrank (Coeff m) V ≤ (2*m*m+d).choose d := by
    simpa [Reduced] using (size (ι:=Reduced m) (K:=Coeff m) d)
  exact (Nat.add_le_add_left j _).trans (k.le.trans q)

theorem transfer {v : Fin r → MvPolynomial (Reduced m) A} {u : Fin r → Reduced m →₀ ℕ}
    (f : A →+* Coeff m) (inj : Function.Injective f) (g : A →+* B)
    (nz : g (selected v u).det ≠ 0)
    (w : ∀ j, MvPolynomial.map f (v j) ∈ words (Reduced m) (Coeff m) d)
    (z : ∀ j, MvPolynomial.map f (v j) ∈ t.reducedIdeal) :
    finrank (Coeff m) (t.through d)+r ≤ (2*m*m+d).choose d :=
  t.relations_bound _ (independent_minor f inj g nz) w z


def HasMinor (d r : ℕ) : Prop :=
  ∃ (S L : Type) (_ : CommRing S) (_ : CommRing L)
    (v : Fin r → MvPolynomial (Reduced m) S) (u : Fin r → Reduced m →₀ ℕ)
    (f : S →+* Coeff m) (g : S →+* L),
    Function.Injective f ∧ g (selected v u).det ≠ 0 ∧
    (∀ j, MvPolynomial.map f (v j) ∈ words (Reduced m) (Coeff m) d) ∧
    (∀ j, MvPolynomial.map f (v j) ∈ t.reducedIdeal)

theorem minor_bound (a : t.HasMinor d r) :
    finrank (Coeff m) (t.through d)+r ≤ (2*m*m+d).choose d := by
  obtain ⟨S,L,b,c,v,u,f,g,i,h,w,z⟩ := a
  exact t.transfer f i g h w z

theorem four_filtered (c : Chart (sparse 4))
    (a : c.HasMinor 4 43710) (b : c.HasMinor 5 387869) :
    finrank (Coeff 4) (c.through 4)≤15195 ∧ finrank (Coeff 4) (c.through 5)≤48028 ∧
    (31186≤edDegree 4 → 15991≤c.deficit 4) ∧
    (GenericCount 4 65664 → 17636≤c.deficit 5) ∧
    (c.deficit 5≤17635 → ¬∀ m, 1≤m → GenericCount m (prediction m)) := by
  have t₄ := c.minor_bound a
  have t₅ := c.minor_bound b
  rw [show Nat.choose (2*4*4+4) 4=58905 by decide] at t₄
  rw [show Nat.choose (2*4*4+5) 5=435897 by decide] at t₅
  have h := c.decomposition 4
  have j := c.decomposition 5
  refine ⟨by omega,by omega,by omega,fun g => ?_,fun v => sparse_disproof ?_⟩
  · rw [generic_iff_degree] at g
    omega
  rw [sparse_dimension]
  omega

end Chart

end SP03.Series.Gauge.Plane.Pole.Compress
end
