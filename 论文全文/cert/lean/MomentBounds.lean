import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
Algebraic estimates for the cube, Chapter 11, Section 11.5.
All decimal literals in this file denote exact rational numbers in the real field.
-/

namespace MomentBounds

/-- The elementary estimate on (E-J)^2, using (4). -/
theorem sumDiffSq (e δ D : ℝ)
    (hδ : 0 ≤ δ) (hD : 0 ≤ D)
    (he : |e| ≤ 0.112)
    (he' : |e| ≤ 0.911 * (1.022 * δ + 0.291 * D)) :
    e ^ 2 / 24 ≤ 0.00435 * δ + 0.00124 * D := by
  have h := mul_le_mul he he' (abs_nonneg e) (by norm_num)
  rw [← sq, sq_abs] at h
  linarith only [h, hδ, hD]

/-- The linear system following (4).  x is r², D is r²+s² and B is B₀.
    Exchange the two radii for the estimate on n₀. -/
theorem linEstimate (l n x δ D B : ℝ)
    (hδ : 0 ≤ δ) (hD : 0 ≤ D)
    (hl : (5*l+n)/4 ≤ 0.285*x+B+1.04*δ)
    (hn : B-1.04*δ ≤ (l+5*n)/4)
    (hB : B ≤ D/4+3*(0.00435*δ+0.00124*D)) :
    l ≤ 0.2375*x+0.1692*D+1.05*δ := by
  linarith only [hl, hn, hB, hδ, hD]

/-- Estimate k_l-1/2 by the variation and a term of order D.
    C represents (A+B)^2, x represents r². -/
theorem radiusEstimate (k l x δ D C : ℝ)
    (hδ : 0 ≤ δ) (hx : 0 ≤ x) (hxD : x ≤ D) (hD : D ≤ 0.006272)
    (hC : 2.53 ≤ C) (hk : k ≤ 0.581)
    (hl : l ≤ 0.2375*x+0.1692*D+1.05*δ)
    (hid : (k-1/2)*C = 3*l-(1-k/2)*x) :
    k - 1/2 ≤ 1.25*δ+0.00128 := by
  have h1 := mul_le_mul_of_nonneg_right hk hx
  have h2 : 0 ≤ 1.25*δ+0.00128 := by linarith only [hδ]
  have h3 := mul_le_mul_of_nonneg_left hC h2
  apply le_of_mul_le_mul_right _ (show 0 < C by linarith only [hC])
  linarith only [hid, hl, h1, h3, hD, hxD, hδ]

/-- The cost of (r-s)^2 pays for the s² error, by completing the square. -/
theorem radiusDifference (r s : ℝ) :
    -0.0031*r^2 ≤ (r-s)^2/24 - 0.0015*(r^2+s^2) := by
  linarith only [sq_nonneg (241*s-250*r), sq_nonneg r]

/-- The mean estimate before the three angles are restored. -/
theorem meanEstimate (r s δ e k j : ℝ)
    (hδ : 0 ≤ δ) (hD : r^2+s^2 ≤ 0.006272)
    (he : e^2/24 ≤ 0.00435*δ+0.00124*(r^2+s^2))
    (hk : k-1/2 ≤ 1.25*δ+0.00128)
    (hj : j-1/2 ≤ 1.25*δ+0.00128) :
    -0.0057*δ-0.0031*r^2 ≤
      ((r-s)^2-e^2)/24-((k-1/2)*r^2+(j-1/2)*s^2)/6 := by
  have h1 := mul_le_mul_of_nonneg_right hk (sq_nonneg r)
  have h2 := mul_le_mul_of_nonneg_right hj (sq_nonneg s)
  have h3 := mul_le_mul_of_nonneg_left hD hδ
  linarith only [h1, h2, h3, hδ, he, sq_nonneg r, sq_nonneg s, radiusDifference r s]

/-- Equation (6). V is the weighted mean before moving mass,
    h is h_lin and u is the error before restoring the angles. -/
theorem shiftedMean (r δ V h u : ℝ)
    (hδ : 0.1*r^2 ≤ δ)
    (hu : -0.0057*δ-0.0031*r^2 ≤ u)
    (hangle : u-0.0067*δ ≤ V-h) :
    h ≤ V+0.05*δ := by
  linarith only [hδ, hu, hangle, sq_nonneg r]


/-- Error when restoring the angles. Here z,w,d stand for their sines. -/
theorem angleEstimate (δ z w d : ℝ) (hδ : 0 ≤ δ)
    (hz : |z| ≤ 0.028) (hz' : |z| ≤ 2.88*δ)
    (hw : |w| ≤ 0.056) (hw' : |w| ≤ 1.15*δ)
    (hd : |d| ≤ 0.056) (hd' : |d| ≤ 0.575*δ) :
    0.0308*z^2+0.0308*w^2+0.067*d^2 ≤ 0.0067*δ := by
  have p := mul_le_mul hz hz' (abs_nonneg z) (by norm_num)
  have q := mul_le_mul hw hw' (abs_nonneg w) (by norm_num)
  have t := mul_le_mul hd hd' (abs_nonneg d) (by norm_num)
  rw [← sq, sq_abs] at p q t
  linarith only [p,q,t,hδ]

/-- The large-spread branch, from the geometric bounds of (1)-(4) and the
    exact mean identity. The notation C and C' is (A+B)^2 and (U+V)^2;
    k,j are k_l,k_f; e is E-J. h is h_lin, and V is the unshifted mean. -/
theorem cubeLarge (r s δ e k j l n C C' B V h z w d : ℝ)
    (hlarge : 0.1*r^2 ≤ δ)
    (hr : |r| ≤ 0.056) (hs : |s| ≤ 0.056)
    (he : |e| ≤ 0.112)
    (he' : |e| ≤ 0.911*(1.022*δ+0.291*(r^2+s^2)))
    (hB : B = ((r+s)^2+e^2)/8)
    (hk : 0.43 ≤ k) (hk' : k ≤ 0.581)
    (hj : 0.43 ≤ j) (hj' : j ≤ 0.581)
    (hC : 2.53 ≤ C) (hC' : 2.53 ≤ C')
    (hkl : (k-1/2)*C = 3*l-(1-k/2)*r^2)
    (hjn : (j-1/2)*C' = 3*n-(1-j/2)*s^2)
    (hl : |(5*l+n)/4-((1-k)*r^2/2+B)| ≤ 1.04*δ)
    (hn : |(l+5*n)/4-((1-j)*s^2/2+B)| ≤ 1.04*δ)
    (hz : |z| ≤ 0.028) (hz' : |z| ≤ 2.88*δ)
    (hw : |w| ≤ 0.056) (hw' : |w| ≤ 1.15*δ)
    (hd : |d| ≤ 0.056) (hd' : |d| ≤ 0.575*δ)
    (hV : ((r-s)^2-e^2)/24-((k-1/2)*r^2+(j-1/2)*s^2)/6
            -(0.0308*z^2+0.0308*w^2+0.067*d^2) ≤ V-h) :
    h ≤ V+0.05*δ := by
  have hδ : 0 ≤ δ := by linarith only [hlarge, sq_nonneg r]
  have hD := add_nonneg (sq_nonneg r) (sq_nonneg s)
  have hD' : r^2+s^2 ≤ 0.006272 := by
    have p := mul_le_mul hr hr (abs_nonneg r) (by norm_num)
    have q := mul_le_mul hs hs (abs_nonneg s) (by norm_num)
    rw [← sq, sq_abs] at p q
    linarith only [p,q]
  have hE := sumDiffSq e δ _ hδ hD he he'
  have hB' : B ≤ (r^2+s^2)/4+3*(0.00435*δ+0.00124*(r^2+s^2)) := by
    linarith only [hE,hB,sq_nonneg (r-s)]
  have pl := linEstimate l n (r^2) δ (r^2+s^2) B hδ hD
    (by linarith only [(abs_le.mp hl).2, mul_le_mul_of_nonneg_right hk (sq_nonneg r)])
    (by linarith only [(abs_le.mp hn).1, mul_le_mul_of_nonneg_right hj' (sq_nonneg s),
        sq_nonneg s]) hB'
  have pn := linEstimate n l (s^2) δ (r^2+s^2) B hδ hD
    (by linarith only [(abs_le.mp hn).2, mul_le_mul_of_nonneg_right hj (sq_nonneg s)])
    (by linarith only [(abs_le.mp hl).1, mul_le_mul_of_nonneg_right hk' (sq_nonneg r),
        sq_nonneg r]) hB'
  have pk := radiusEstimate k l (r^2) δ (r^2+s^2) C hδ (sq_nonneg r)
    (by linarith only [sq_nonneg s]) hD' hC hk' pl hkl
  have pj := radiusEstimate j n (s^2) δ (r^2+s^2) C' hδ (sq_nonneg s)
    (by linarith only [sq_nonneg r]) hD' hC' hj' pn hjn
  have ha := angleEstimate δ z w d hδ hz hz' hw hw' hd hd'
  exact shiftedMean r δ V h _ hlarge (meanEstimate r s δ e k j hδ hD' hE pk pj)
    (by linarith only [ha,hV])

end MomentBounds

#print axioms MomentBounds.sumDiffSq
#print axioms MomentBounds.linEstimate
#print axioms MomentBounds.radiusEstimate
#print axioms MomentBounds.radiusDifference
#print axioms MomentBounds.meanEstimate
#print axioms MomentBounds.shiftedMean
#print axioms MomentBounds.angleEstimate
#print axioms MomentBounds.cubeLarge
