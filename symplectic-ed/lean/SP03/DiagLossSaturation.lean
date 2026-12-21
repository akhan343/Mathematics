module
public import SP03.DiagLossBandsStep

/-! Saturation for any integral Hahn lifting of a finite critical fiber. -/
@[expose] public section
noncomputable section
namespace SP03.Series.DiagonalLoss
open Matrix Gauge.Plane.Pole PrimeLift PrimeFiber
variable {m n : ℕ} {D V : ComplexMat m} {U Z : Mat m F}

open HahnSeries

variable {a p : ℚ} {g x : Entry m → H m} {w : H m}

theorem clear_orders (f : Finite {Y // critical D Y})
    (e : ∀ i, (g i).coeff 0 = PrimeFiber.equations D i)
    (h : ∀ i, Lower p (g i-C ((g i).coeff 0))) (pos : 0<p)
    (v : ∀ i, Lower (-(n:ℚ)*p) (x i))
    (k : ∑ i, x i * g i=w) (z : Lower 0 w) :
    ∃ y : Entry m → H m, (∀ i, Lower 0 (y i)) ∧ ∑ i, y i * g i=w := by
  induction n generalizing x with
  | zero => exact ⟨x,by simpa using v,k⟩
  | succ n ih =>
    have u : -((n+1:ℕ):ℚ)*p+p = -(n:ℚ)*p := by push_cast; ring
    have q : -((n+1:ℕ):ℚ)*p+p ≤ 0 := by rw [u,neg_mul]; exact neg_nonpos.mpr (by positivity)
    obtain ⟨y,b,c⟩ := raise_order f e h v q k z
    rw [u] at b
    exact ih b c

theorem initial_relation (f : Finite {Y // critical D Y})
    (e : ∀ i, (g i).coeff 0 = PrimeFiber.equations D i) (v : ∀ i, Lower 0 (g i))
    (k : ∑ i, x i * g i=w) (z : Lower 0 w) :
    w.coeff 0 ∈ PrimeFiber.ideal D := by
  obtain ⟨p,pos,b⟩ := common_gap g Finset.univ v
  obtain ⟨a,t⟩ := (Set.finite_range (fun i => (x i).order)).bddBelow
  obtain ⟨n,j⟩ := exists_nat_gt (-a/p)
  have r : ∀ i, Lower (-(n:ℚ)*p) (x i) := by
    intro i q l
    apply coeff_eq_zero_of_lt_order
    have h : a ≤ (x i).order := t ⟨i,rfl⟩
    rw [neg_mul] at l
    linarith [(div_lt_iff₀ pos).mp j]
  obtain ⟨y,c,h⟩ := clear_orders f e (fun i => b i (Finset.mem_univ i)) pos r k z
  rw [← h,coeff_sum]
  apply Ideal.sum_mem
  intro i _
  rw [(c i).const_coeff (v i),e]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i,rfl⟩)

abbrev embed (m : ℕ) : F →+* H m := mapRingHom MvPolynomial.C
def expand (m : ℕ) : Pol m F →+* H m :=
  MvPolynomial.eval₂Hom (embed m) (fun i => C (MvPolynomial.X i))

abbrev embedPoly (m : ℕ) : Pol m integral →+* Pol m F :=
  MvPolynomial.map integral.subtype

theorem expansion (Q : Pol m integral) :
    Lower 0 (expand m (embedPoly m Q)) ∧
      (expand m (embedPoly m Q)).coeff 0 = MvPolynomial.map reduction Q := by
  induction Q using MvPolynomial.induction_on with
  | C c =>
    rw [embedPoly,MvPolynomial.map_C,MvPolynomial.map_C,expand,MvPolynomial.eval₂Hom_C]
    refine ⟨fun q l => ?_,by rw [embed,coeff_mapRingHom]; rfl⟩
    rw [embed,coeff_mapRingHom,show (integral.subtype c).coeff q=0 from nonneg c.property q l,
      map_zero]
  | add _ _ ih jh =>
    rw [map_add,map_add,map_add,coeff_add,ih.2,jh.2]
    refine ⟨fun q l => ?_,rfl⟩
    rw [coeff_add,ih.1 q l,jh.1 q l,add_zero]
  | mul_X Q i ih =>
    rw [map_mul,map_mul,map_mul,show expand m (embedPoly m (MvPolynomial.X i))=
      HahnSeries.single (0:ℚ) (MvPolynomial.X i) from by
      rw [embedPoly,MvPolynomial.map_X,expand,MvPolynomial.eval₂Hom_X']; rfl,
      MvPolynomial.map_X,coeff_mul_single,sub_zero,ih.2]
    refine ⟨fun q l => ?_,rfl⟩
    rw [coeff_mul_single,sub_zero,ih.1 q l,zero_mul]

theorem contract (f : Finite {Y // critical D Y})
    {A : Mat m integral} (r : reduction.mapMatrix A=D) {Q : Pol m integral}
    (u : embedPoly m Q ∈ PrimeFiber.ideal (integral.subtype.mapMatrix A)) :
    MvPolynomial.map reduction Q ∈ PrimeFiber.ideal D := by
  obtain ⟨x,b⟩ := Ideal.mem_span_range_iff_exists_fun.mp u
  have y := congrArg (expand m) b
  simp only [map_sum,map_mul,← PrimeFiber.map_equations] at y
  rw [← (expansion Q).2]
  apply initial_relation f (g:=fun i => expand m (embedPoly m (PrimeFiber.equations A i)))
    _ (fun i => (expansion _).1) y (expansion Q).1
  intro i
  rw [(expansion _).2,PrimeFiber.map_equations,r]

end SP03.Series.DiagonalLoss
end
