import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Chapter 9, Lemma 9.5. The homogeneous form of the four positive
    polynomials covers both endpoints of 1/5 ≤ t ≤ 1. -/

namespace Plane
noncomputable section

def M (t : ℝ) := 25+20*t+25*t^2
def Bu (t q : ℝ) := 8*t^3+32*t^2+24*t+2*q*(3+2*t-t^2)
def Bv (t q : ℝ) := 24*t^2+32*t+8+2*q*(1-2*t-3*t^2)
def Eu (t q : ℝ) := 48*(1-t^3)-8*q*(5+3*t^2-2*t^3)
def Ev (t q : ℝ) := 48*(t^5-t^2)+8*q*(5*t^4+3*t^2-2*t)

def Pu (t q : ℝ) := -8*(1+t)*(M t)^2+21*M t*Bu t q+441*Eu t q
def Pv (t q : ℝ) := -8*(1+t)*(M t)^2+21*M t*Bv t q+441*Ev t q

def hom (t a b c d e f : ℝ) : ℝ :=
  let x := 5*(1-t)
  let y := 5*t-1
  a*x^5+b*x^4*y+c*x^3*y^2+d*x^2*y^3+e*x*y^4+f*y^5

theorem hom_pos (t a b c d e f : ℝ) (hl : 1/5 ≤ t) (hu : t ≤ 1)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) (he : 0 < e) (hf : 0 < f) :
    0 < hom t a b c d e f := by
  unfold hom
  dsimp only
  have hx : 0 ≤ 5*(1-t) := by linarith
  have hy : 0 ≤ 5*t-1 := by linarith
  rcases lt_or_eq_of_le hu with h|h
  · have hx' : 0 < 5*(1-t) := by linarith
    positivity
  · have hy' : 0 < 5*t-1 := by linarith
    positivity


theorem u_zero (t : ℝ) :
    400000 * Pu t 0 = hom t 6339600 31897800 64209600 63294000 30870000 6125000 := by
  unfold Pu M Bu Eu hom
  ring

theorem u_zero_pos (t : ℝ) (hl : 1/5 ≤ t) (hu : t ≤ 1) :
    0 < Pu t 0 := by
  have hp : 0 < hom t 6339600 31897800 64209600 63294000 30870000 6125000 := by
    apply hom_pos t _ _ _ _ _ _ hl hu <;> positivity
  rw [← u_zero] at hp
  linarith


theorem u_max (t : ℝ) :
    400000 * Pu t (2/5) = hom t 4187520 21495240 43913520 43898400 22050000 4655000 := by
  unfold Pu M Bu Eu hom
  ring

theorem u_max_pos (t : ℝ) (hl : 1/5 ≤ t) (hu : t ≤ 1) :
    0 < Pu t (2/5) := by
  have hp : 0 < hom t 4187520 21495240 43913520 43898400 22050000 4655000 := by
    apply hom_pos t _ _ _ _ _ _ hl hu <;> positivity
  rw [← u_max] at hp
  linarith


theorem v_zero (t : ℝ) :
    400000 * Pv t 0 = hom t 76896 1355400 2772000 3318000 5880000 6125000 := by
  unfold Pv M Bv Ev hom
  ring

theorem v_zero_pos (t : ℝ) (hl : 1/5 ≤ t) (hu : t ≤ 1) :
    0 < Pv t 0 := by
  have hp : 0 < hom t 76896 1355400 2772000 3318000 5880000 6125000 := by
    apply hom_pos t _ _ _ _ _ _ hl hu <;> positivity
  rw [← v_zero] at hp
  linarith


theorem v_max (t : ℝ) :
    400000 * Pv t (2/5) = hom t 21456 367560 126000 1310400 7056000 7595000 := by
  unfold Pv M Bv Ev hom
  ring

theorem v_max_pos (t : ℝ) (hl : 1/5 ≤ t) (hu : t ≤ 1) :
    0 < Pv t (2/5) := by
  have hp : 0 < hom t 21456 367560 126000 1310400 7056000 7595000 := by
    apply hom_pos t _ _ _ _ _ _ hl hu <;> positivity
  rw [← v_max] at hp
  linarith

theorem interpolate (x y q : ℝ) (hx : 0 < x) (hy : 0 < y)
    (hq : 0 ≤ q) (hq' : q ≤ 2/5) :
    0 < (2-5*q)*x+5*q*y := by
  rcases lt_or_eq_of_le hq with h|h
  · have : 0 ≤ 2-5*q := by linarith
    positivity
  · rw [← h]
    ring_nf
    positivity

theorem pu_pos (t q : ℝ) (hl : 1/5 ≤ t) (hu : t ≤ 1)
    (hq : 0 ≤ q) (hq' : q ≤ 2/5) : 0 < Pu t q := by
  have hp := interpolate _ _ _ (u_zero_pos t hl hu) (u_max_pos t hl hu) hq hq'
  have he : (2-5*q)*Pu t 0+5*q*Pu t (2/5) = 2*Pu t q := by
    unfold Pu Bu Eu
    ring
  rw [he] at hp
  linarith

theorem pv_pos (t q : ℝ) (hl : 1/5 ≤ t) (hu : t ≤ 1)
    (hq : 0 ≤ q) (hq' : q ≤ 2/5) : 0 < Pv t q := by
  have hp := interpolate _ _ _ (v_zero_pos t hl hu) (v_max_pos t hl hu) hq hq'
  have he : (2-5*q)*Pv t 0+5*q*Pv t (2/5) = 2*Pv t q := by
    unfold Pv Bv Ev
    ring
  rw [he] at hp
  linarith

/-- Derivative in the first variable of the expression for 2F₂ after
    removing the square roots, by the product rule. -/
def firstDeriv (u v k : ℝ) : ℝ :=
  8*(5*u^4*(u-k)+u^5)
  -2*(2*v+k)*((1-u*v)^2+(1-u^2)*(1-v^2))
  -2*(v*(u-k)+u*(v+k))*(-2*v*(1-u*v)-2*u*(1-v^2))
  +4*v*(u*(1-v^2)*(u-k)+v*(1-u^2)*(v+k))
  -4*(1-u*v)*((1-v^2)*(2*u-k)-2*u*v*(v+k))

theorem firstDeriv_u (u t q : ℝ) :
    firstDeriv u (u*t) (u*q) = u*(-8*(1+t)+u^2*Bu t q+u^4*Eu t q) := by
  unfold firstDeriv Bu Eu
  ring

theorem firstDeriv_v (u t q : ℝ) :
    firstDeriv (u*t) u (-(u*q)) = u*(-8*(1+t)+u^2*Bv t q+u^4*Ev t q) := by
  unfold firstDeriv Bv Ev
  ring

end
end Plane

#print axioms Plane.hom_pos
#print axioms Plane.u_zero
#print axioms Plane.u_zero_pos
#print axioms Plane.u_max
#print axioms Plane.u_max_pos
#print axioms Plane.v_zero
#print axioms Plane.v_zero_pos
#print axioms Plane.v_max
#print axioms Plane.v_max_pos
#print axioms Plane.interpolate
#print axioms Plane.pu_pos
#print axioms Plane.pv_pos
#print axioms Plane.firstDeriv_u
#print axioms Plane.firstDeriv_v
