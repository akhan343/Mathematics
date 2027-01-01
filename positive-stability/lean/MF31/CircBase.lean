module

public import MF31.FiveGap

/-! Polynomial coordinates and the two-term orbit sum used in the order-five certificate.
Each monomial of weighted degree fourteen is paired with its image under the
permutation of residue classes given by multiplication by two modulo five. -/
@[expose] public section
namespace MF31.Circ
noncomputable section

set_option maxHeartbeats 8000000
set_option maxRecDepth 8000

section
variable {α : Type} [Add α] [Sub α] [Mul α] [∀ n : ℕ, OfNat α n]

def mp (a b _c _d e : α) : α :=
  (a*a) - b*e

def mq (a _b c d _e : α) : α :=
  (a*a) - c*d

def mD (a b c d e : α) : α :=
  (a*a*a) - 2*a*b*e - a*c*d + (b*b)*d + c*(e*e)

def mE (a b c d e : α) : α :=
  (a*a*a) - a*b*e - 2*a*c*d + b*(c*c) + (d*d)*e

def mg (a b c d e : α) : α :=
  (a*a*a*a) - 3*(a*a)*b*e - 3*(a*a)*c*d + 2*a*(b*b)*d + 2*a*b*(c*c) + 2*a*c*(e*e) + 2*a*(d*d)*e - (b*b*b)*c + (b*b)*(e*e)
    - b*c*d*e - b*(d*d*d) - (c*c*c)*e + (c*c)*(d*d) - d*(e*e*e)

def mh (a b c d e : α) : α :=
  (a*a*a*a*a) - 5*(a*a*a)*b*e - 5*(a*a*a)*c*d + 5*(a*a)*(b*b)*d + 5*(a*a)*b*(c*c) + 5*(a*a)*c*(e*e) + 5*(a*a)*(d*d)*e -
    5*a*(b*b*b)*c + 5*a*(b*b)*(e*e) - 5*a*b*c*d*e - 5*a*b*(d*d*d) - 5*a*(c*c*c)*e + 5*a*(c*c)*(d*d) - 5*a*d*(e*e*e) +
    (b*b*b*b*b) - 5*(b*b*b)*d*e + 5*(b*b)*(c*c)*e + 5*(b*b)*c*(d*d) - 5*b*(c*c*c)*d - 5*b*c*(e*e*e) + 5*b*(d*d)*(e*e) + (c*c*c*c*c) +
    5*(c*c)*d*(e*e) - 5*c*(d*d*d)*e + (d*d*d*d*d) + (e*e*e*e*e)

def mr (a b c d e : α) : α := (a*a)+2*b*e+2*c*d
def mb (a b c d e : α) : α := 2*a*b+2*c*e+(d*d)
def mc (a b c d e : α) : α := 2*a*c+(b*b)+2*d*e
def md (a b c d e : α) : α := 2*a*d+2*b*c+(e*e)
def me (a b c d e : α) : α := 2*a*e+2*b*d+(c*c)

def mR (a b c d e : α) : α :=
  mp (mr a b c d e) (mb a b c d e) (mc a b c d e) (md a b c d e) (me a b c d e)

def mS (a b c d e : α) : α :=
  mq (mr a b c d e) (mb a b c d e) (mc a b c d e) (md a b c d e) (me a b c d e)

def mT (a b c d e : α) : α :=
  mD (mr a b c d e) (mb a b c d e) (mc a b c d e) (md a b c d e) (me a b c d e)

def mU (a b c d e : α) : α :=
  mE (mr a b c d e) (mb a b c d e) (mc a b c d e) (md a b c d e) (me a b c d e)

def mV (a b c d e : α) : α :=
  mg (mr a b c d e) (mb a b c d e) (mc a b c d e) (md a b c d e) (me a b c d e)

def mK (a b c d e : α) : α :=
  a * mg a b c d e - (mp a b c d e + mq a b c d e) * (mD a b c d e + mE a b c d e)

def cert (a p q D E g h r R S T U V K : α) : α :=
     29158200*(a*a*a*D*E*h+a*a*a*E*D*h)
   + 20232860*(a*a*p*q*D*h+a*a*q*p*E*h)
   + 49057880*(a*a*p*q*V+a*a*q*p*V)
   + 20606290*(a*a*p*g*T+a*a*q*g*U)
   + 46358310*(a*a*D*E*T+a*a*E*D*U)
   + 8095179*(a*a*T*U+a*a*U*T)
   + 310733000*(a*p*p*D*E*E+a*q*q*E*D*D)
   + 439987375*(a*p*p*E*E*E+a*q*q*D*D*D)
   + 10220175*(a*p*p*E*T+a*q*q*D*U)
   + 8286220*(a*p*p*E*U+a*q*q*D*T)
   + 80688030*(a*p*q*D*T+a*q*p*E*U)
   + 66096810*(a*p*q*D*U+a*q*p*E*T)
   + 159414500*(a*p*E*E*K+a*q*D*D*K)
   + 80639980*(a*p*E*g*S+a*q*D*g*R)
   + 9074534*(a*p*K*T+a*q*K*U)
   + 62100764*(a*p*K*U+a*q*K*T)
   + 7926785*(a*D*D*D*R+a*E*E*E*S)
   + 48760260*(a*D*D*E*R+a*E*E*D*S)
   + 22836831*(a*D*R*U+a*E*S*T)
   + 14974730*(a*D*S*T+a*E*R*U)
   + 269631500*(p*p*p*E*K+q*q*q*D*K)
   + 2158304*(p*p*p*V+q*q*q*V)
   + 10176950*(p*p*q*q*T+q*q*p*p*U)
   + 677336*(p*p*q*V+q*q*p*V)
   + 4328432*(p*p*r*D*h+q*q*r*E*h)
   + 14307312*(p*p*r*E*h+q*q*r*D*h)
   + 3411808*(p*p*r*V+q*q*r*V)
   + 25608420*(p*p*D*D*R+q*q*E*E*S)
   + 28722320*(p*p*D*D*S+q*q*E*E*R)
   + 136505440*(p*p*D*E*R+q*q*E*D*S)
   + 18757720*(p*p*D*E*S+q*q*E*D*R)
   + 15282820*(p*p*E*E*R+q*q*D*D*S)
   + 2536830*(p*p*R*U+q*q*S*T)
   + 163676*(p*p*S*U+q*q*R*T)
   + 673760*(p*p*h*K+q*q*h*K)
   + 10956940*(p*q*D*D*g+q*p*E*E*g)
   + 19123880*(p*q*D*D*R+q*p*E*E*S)
   + 105056200*(p*q*D*D*S+q*p*E*E*R)
   + 22019740*(p*q*D*E*g+q*p*E*D*g)
   + 131231280*(p*q*D*E*R+q*p*E*D*S)
   + 5046936*(p*q*g*T+q*p*g*U)
   + 337764*(p*q*R*U+q*p*S*T)
   + 406832*(p*q*h*K+q*p*h*K)
   + 898376*(p*r*g*T+q*r*g*U)
   + 6164200*(p*D*D*E*E+q*E*E*D*D)
   + 5989892*(p*D*D*T+q*E*E*U)
   + 9318800*(p*D*D*U+q*E*E*T)
   + 2196092*(p*D*E*T+q*E*D*U)
   + 29310760*(p*D*R*K+q*E*S*K)
   + 103228560*(p*D*S*K+q*E*R*K)
   + 10947112*(p*E*E*T+q*D*D*U)
   + 20964622*(p*E*E*U+q*D*D*T)
   + 19752380*(p*E*S*K+q*D*R*K)
   + 4259504*(p*g*R*S+q*g*S*R)
   + 166058*(p*T*U+q*U*T)
   + 27401430*(r*D*D*D*E+r*E*E*E*D)
   + 66354355*(r*D*D*E*E+r*E*E*D*D)
   + 2994946*(r*D*D*T+r*E*E*U)
   + 4991516*(r*D*D*U+r*E*E*T)
   + 6808796*(r*D*E*T+r*E*D*U)
   + 15666816*(r*D*g*K+r*E*g*K)
   + 15381808*(D*D*R*S+E*E*S*R)
   + 1874688*(D*E*R*S+E*D*S*R)

end

theorem cert_pos (a p q D E g h r R S T U V K : ℝ)
    (ha : 0 < a) (hp : 0 < p) (hq : 0 < q) (hD : 0 < D) (hE : 0 < E)
    (hg : 0 < g) (hh : 0 < h) (hr : 0 < r) (hR : 0 < R)
    (hS : 0 < S) (hT : 0 < T) (hU : 0 < U) (hV : 0 < V)
    (hK : 0 ≤ K) : 0 < cert a p q D E g h r R S T U V K := by
  unfold cert
  positivity

end
end MF31.Circ
