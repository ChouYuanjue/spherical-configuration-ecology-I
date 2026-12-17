import SphereWork.M434.Scalar

namespace Sphere.M434Scalar
open Real
/-- Completing the first two harmonics separately gives a nonnegative gap.
Keeping both second-harmonic squares makes its strictness transparent. -/
theorem squares {s r a b d X Y U V A B : ℝ} (hs : 0 < s)
    (hr : 0 ≤ r) (hr' : r ≤ 1)
    (ha : s/2 ≤ a) (hb : s^2/8 ≤ b) (hd : 0 ≤ d) :
    let gap := a*(X^2+Y^2)+b*(U^2+V^2)+d*(A^2+B^2)+
      2*s*r*X+κ s*r^2*(5+U)+2*s*exp (-s)*r^2
    0 ≤ gap ∧ (gap = 0 → r = 0) := by
  dsimp only
  let k := κ s
  have hk : 0 < k := kappa_pos hs
  have hk' : k < s^2/2 := kappa_lt hs
  have hbal : s*(1-exp (-s)) ≤ 2*k := balance hs
  have hcoef : 0 < b-k/4 := by linarith
  have h0 := mul_nonneg (by linarith : 0 ≤ a-s/2) (sq_nonneg X)
  have h1 := mul_nonneg (by linarith : 0 ≤ a) (sq_nonneg Y)
  have h2 := mul_nonneg (by nlinarith [sq_nonneg s] : 0 ≤ b) (sq_nonneg V)
  have h3 := mul_nonneg hd (add_nonneg (sq_nonneg A) (sq_nonneg B))
  have h4 := mul_nonneg (by linarith : 0 ≤ s/2) (sq_nonneg (X+2*r))
  have h5 := mul_nonneg (by linarith : 0 ≤ k/4) (sq_nonneg (U+2*r^2))
  have h6 := mul_nonneg hcoef.le (sq_nonneg U)
  have h7 := mul_nonneg (show 0 ≤ 4*k-2*s*(1-exp (-s)) by linarith) (sq_nonneg r)
  have h8 := mul_nonneg hk.le (mul_nonneg (sq_nonneg r)
    (show 0 ≤ 1-r^2 by nlinarith [mul_nonneg hr (sub_nonneg.mpr hr'),hr']))
  change 0 ≤ a*(X^2+Y^2)+b*(U^2+V^2)+d*(A^2+B^2)+2*s*r*X+k*r^2*(5+U)+2*s*exp (-s)*r^2 ∧ _
  constructor
  · linarith only [h0,h1,h2,h3,h4,h5,h6,h7,h8]
  · intro he
    change a*(X^2+Y^2)+b*(U^2+V^2)+d*(A^2+B^2)+2*s*r*X+k*r^2*(5+U)+2*s*exp (-s)*r^2 = 0 at he
    have e6 : (b-k/4)*U^2 = 0 := by linarith only [he,h0,h1,h2,h3,h4,h5,h6,h7,h8]
    have e5 : (k/4)*(U+2*r^2)^2 = 0 := by linarith only [he,h0,h1,h2,h3,h4,h5,h6,h7,h8]
    have u0 := (mul_eq_zero.mp e6).resolve_left hcoef.ne'
    have e := (mul_eq_zero.mp e5).resolve_left (by positivity)
    have : U = 0 := by nlinarith
    rw [this] at e
    have sq := sq_eq_zero_iff.mp e
    nlinarith
end Sphere.M434Scalar
