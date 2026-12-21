module
public import SP03.JetFrameBase

/-! The cross terms in the denominator-cleared two-sided Cayley action.
The coefficient matrices V, Q and R already include any stretch. -/
@[expose] public section
noncomputable section
namespace SP03.Series.JetFrame
variable {K : Type} [Field K]

def extra2 (A B V : M K) : M K :=
  (1/2:K) • (A*V + V*B)

def extra3 (A B A₂ B₂ V Q : M K) : M K :=
  (1/2:K) • (A*Q + Q*B + A₂*V + V*B₂) + (1/4:K) • (A*V*B)

def extra4 (A B A₂ B₂ A₃ B₃ V Q R : M K) : M K :=
  (1/2:K) • (A*R + R*B + A₂*Q + Q*B₂ + A₃*V + V*B₃) +
    (1/4:K) • (A*V*B₂ + A₂*V*B + A*Q*B)

end SP03.Series.JetFrame
end
