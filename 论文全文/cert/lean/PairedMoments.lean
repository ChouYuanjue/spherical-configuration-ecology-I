import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Section 12.4. Pairing contributions, the recurrence before division,
    the two endpoints of a reserve estimate, and the use of multiplicities.
    No interval computation is assumed by the definitions. -/
namespace PairedMoments

/-- Equation (8), allowing w = 0, with p and q the two weights. -/
theorem pair (p q w L D R : ℝ) (h : p-q = 2*w*R) :
    (p*(L+w+D)+q*(L-w-D))/2 = (p+q)/2*L + (p-q)/2*D + R*w^2 := by
  linarith only [congrArg (fun z : ℝ => z*w) h]

/-- The defining equations for the new mean and half difference
    when both powers are raised by one. No cancellation of w. -/
theorem nextWeights (p q w v A R : ℝ)
    (hp : p = A+w*R) (hq : q = A-w*R) :
    (v+w)*p = (v*A+w^2*R)+w*(A+v*R) ∧
    (v-w)*q = (v*A+w^2*R)-w*(A+v*R) := by
  rw [hp, hq]
  constructor <;> ring

/-- Cross-multiplied form of (10). Input s = R/A, output t = R'/A'. -/
theorem ratioStep (v w A s t : ℝ) (ha : 0 < A)
    (h : (v*A+w^2*(s*A))*t = A+v*(s*A)) :
    (v+w^2*s)*t = 1+v*s := by
  apply mul_left_cancel₀ ha.ne'
  linarith only [h]

/-- Interpolate the two endpoint tests, including equality at the ends. -/
theorem twoEnds (L D x : ℝ) (hm : 0 < L-D) (hp : 0 < L+D)
    (hl : -1 ≤ x) (hr : x ≤ 1) : 0 < L+x*D := by
  rcases le_total 0 D with h|h
  · linarith only [hm, mul_nonneg (sub_nonneg.mpr hl) h]
  · linarith only [hp, mul_nonneg (sub_nonneg.mpr hr) (neg_nonneg.mpr h)]

/-- Each group of multiplicity two may use a fraction c of group i.
    E = 0 is allowed for a nonsplit pair. -/
theorem fourCorners (L D P E c x y : ℝ)
    (hmm : 0 < L-D+c*(P-E)) (hmp : 0 < L-D+c*(P+E))
    (hpm : 0 < L+D+c*(P-E)) (hpp : 0 < L+D+c*(P+E))
    (xl : -1 ≤ x) (xr : x ≤ 1) (yl : -1 ≤ y) (yr : y ≤ 1) :
    0 < L+x*D+c*(P+y*E) := by
  have h₁ := twoEnds (L+c*(P-E)) D x (by linarith) (by linarith) xl xr
  have h₂ := twoEnds (L+c*(P+E)) D x (by linarith) (by linarith) xl xr
  have h := twoEnds (L+x*D+c*P) (c*E) y (by linarith) (by linarith) yl yr
  linarith only [h]

/-- a = weight of a group of multiplicity four, b,d = the other weights.
    The two coefficients u,v can independently be zero (unmerged) or 1/2.
    The weaker conditions b*u <= a, d*v <= a are sufficient. -/
theorem reserve (a b d X Y Z u v : ℝ)
    (hb : 0 < b) (hd : 0 < d) (hx : 0 < X)
    (h₁ : b*u ≤ a) (h₂ : d*v ≤ a)
    (hy : 0 < Y+u*X) (hz : 0 < Z+v*X) :
    0 < 4*a*X + 2*b*Y + 2*d*Z := by
  have h : 0 ≤ (4*a-2*b*u-2*d*v)*X := mul_nonneg (by linarith) hx.le
  linarith only [h, mul_pos hb hy, mul_pos hd hz]

end PairedMoments

#print axioms PairedMoments.pair
#print axioms PairedMoments.nextWeights
#print axioms PairedMoments.ratioStep
#print axioms PairedMoments.twoEnds
#print axioms PairedMoments.fourCorners
#print axioms PairedMoments.reserve
