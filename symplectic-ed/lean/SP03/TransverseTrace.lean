module
public import SP03.TransverseProjection

/-! On the transverse space an isotropic leading term has zero price,
as does a tangent to a symplectic leading term. -/
@[expose] public section
noncomputable section
namespace SP03.Series
open Matrix
variable {m : ℕ} {H P Q V D A B T R S : ComplexMat m}

def compress (P Q D : ComplexMat m) := Q*D*P

theorem Infinitesimal.adj (h : Infinitesimal H D) : Infinitesimal (sharp H) (sharp D) := by
  exact ⟨by simpa using h.right,by simpa using h.left⟩

theorem compressed_adjoint (p : Cut H P) (q : Cut (sharp H) Q) (A : ComplexMat m) :
    sharp (compress P Q A) = compress Q P (sharp A) := by
  rw [compress,compress,sharp_mul,sharp_mul,p.self,q.self,Matrix.mul_assoc]

theorem Infinitesimal.vanish (h : Infinitesimal H D) (p : Cut H P) :
    P*sharp D*H = 0 ∧ sharp H*D*P=0 := by
  constructor
  · rw [Matrix.mul_assoc,eq_neg_of_add_eq_zero_left h.left,mul_neg,
      ← Matrix.mul_assoc,p.reverse,zero_mul,neg_zero]
  · rw [eq_neg_of_add_eq_zero_right h.left,neg_mul,Matrix.mul_assoc,p.zero,mul_zero,neg_zero]

theorem Normal.vanish (h : Normal H V) (p : Cut H P) :
    P*sharp V*H = 0 ∧ sharp H*V*P=0 := by
  constructor
  · rw [Matrix.mul_assoc,← h.left,← Matrix.mul_assoc,p.reverse,zero_mul]
  · rw [h.left,Matrix.mul_assoc,p.zero,mul_zero]

theorem compressed_product (p : Cut H P) (q : Cut (sharp H) Q)
    (a : P*sharp A*H=0) (b : sharp H*B*P=0) :
    sharp (compress P Q A)*compress P Q B = P*(sharp A*B)*P := by
  rw [compressed_adjoint p q,compress,compress,← Matrix.mul_assoc,
    ← Matrix.mul_assoc,Matrix.mul_assoc _ Q Q,q.sq,Matrix.mul_assoc _ B,
    q.insert _ _ (by rwa [sharp_sharp]) (by rwa [← Matrix.mul_assoc]),
    ← Matrix.mul_assoc,Matrix.mul_assoc P]

theorem compressed_reverse (p : Cut H P) (q : Cut (sharp H) Q)
    (d : Infinitesimal H D) :
    compress P Q D*sharp (compress P Q D) = Q*(D*sharp D)*Q := by
  have w : Cut (sharp (sharp H)) P := by simpa using p
  have k := compressed_product q w (d.adj.vanish q).1 (d.adj.vanish q).2
  rw [compressed_adjoint q w,sharp_sharp] at k
  rw [compressed_adjoint p q]
  exact k

theorem compressed_trace (p : Cut H P) (q : Cut (sharp H) Q)
    (d : Infinitesimal H D) (n : Normal H V) :
    (sharp (compress P Q D)*compress P Q V).trace = (sharp D*V).trace := by
  rw [compressed_product p q (d.vanish p).1 (n.vanish p).2,
    trace_mul_cycle,p.sq,p.keep _ _ d n]

theorem isotropic_price (g : T*sharp T=0) (n : sharp T*S=sharp S*T) :
    (sharp T*S).trace = 0 := by
  apply (Matrix.isNilpotent_trace_of_isNilpotent (M:=sharp T*S) _).eq_zero
  refine ⟨2,?_⟩
  rw [sq]
  conv => lhs; lhs; rw [n]
  rw [← Matrix.mul_assoc,Matrix.mul_assoc (sharp S),g,mul_zero,zero_mul]

theorem tangent_price (g : T*sharp T=Q) (s : Q*S=S) (n : sharp T*S=sharp S*T)
    (r : sharp R*T+sharp T*R=0) : (sharp R*S).trace=0 := by
  have e := trace_perp (show sharp (sharp T*S)=sharp T*S by rw [sharp_mul,sharp_sharp,n])
    (show sharp (sharp R*T) = -(sharp R*T) by
      rw [sharp_mul,sharp_sharp,eq_neg_of_add_eq_zero_right r])
  rwa [trace_mul_comm,Matrix.mul_assoc,← Matrix.mul_assoc T,g,s] at e

end SP03.Series
end
