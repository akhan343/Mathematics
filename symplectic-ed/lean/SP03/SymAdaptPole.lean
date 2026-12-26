module
public import SP03.SymTraceSpectral

/-! The input identities of a maximal-rank summand, in ambient coordinates. -/
@[expose] public section
noncomputable section
namespace SP03.SymmetricCut.Place.Adapt
open Matrix PrimeFiber PrimeLift Series.Gauge.Plane.Pole.Compress TracePole
variable {m p : ℕ} [Fact p.Prime]

structure Pole (D : Mat m (k p)) (t : O p) (Z P Q : Mat m (O p)) : Prop where
  ne : t ≠ 0
  small : red p t = 0
  ps : Pᵀ = P
  qs : Qᵀ = Q
  pi : P * P = P
  qi : Q * Q = Q
  pj : P * J₀ m (O p) = J₀ m (O p) * P
  qj : Q * J₀ m (O p) = J₀ m (O p) * Q
  pz : P * Z = Z
  zq : Z * Q = Z
  col : Zᵀ * J₀ m (O p) * Z = (t*t) • (Q * J₀ m (O p))
  row : Z * J₀ m (O p) * Zᵀ = (t*t) • (P * J₀ m (O p))
  left : ∃ E, J₀ m (O p) * (Z * Zᵀ) - Z * Zᵀ * J₀ m (O p) = t • E
  right : ∃ E, J₀ m (O p) * (Zᵀ * Z) - Zᵀ * Z * J₀ m (O p) = t • E
  cubic : ∃ H, Z * Zᵀ * Z = t • H ∧
    (red p).mapMatrix H = (red p).mapMatrix Z * Dᵀ * (red p).mapMatrix Z
  ns : let U := (red p).mapMatrix P * D * (red p).mapMatrix Q
       let N := spectral U ((red p).mapMatrix Z)
       Nᵀ = N
  ms : let U := (red p).mapMatrix P * D * (red p).mapMatrix Q
       let M := spectral Uᵀ ((red p).mapMatrix Z)ᵀ
       Mᵀ = M

structure Half (Z P Q : Mat m (O p)) : Prop where
  left : ((red p).mapMatrix P).rank = 2 * ((red p).mapMatrix Z).rank
  right : ((red p).mapMatrix Q).rank = 2 * ((red p).mapMatrix Z).rank

end SP03.SymmetricCut.Place.Adapt
end
