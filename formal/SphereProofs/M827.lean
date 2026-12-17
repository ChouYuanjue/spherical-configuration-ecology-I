import SphereTasks.Part7
import SphereTasks.Part8AB
import Mathlib.Tactic.Linarith

namespace Sphere.Proofs
open Sphere.Tasks
open scoped RealInnerProductSpace

namespace M827

private theorem inner_xyz (a b c x y z : ℝ) :
    ⟪xyz a b c,xyz x y z⟫ = a*x+b*y+c*z := by
  simp [xyz, PiLp.inner_apply, Fin.sum_univ_succ]
  ring

/-- A single plane with product at most q already forces the threshold. -/
private theorem bound (h : M701) {u v q : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hu' : u < 1) (hv' : v < 1)
    (hq : 0 < q) (hq' : q < 1/3) (u2 : 2*u^2 ≤ 1+q) (v2 : 2*v^2 ≤ 1+q)
    (hr : rimRadius u * rimRadius v - u*v ≤ q) (huv : u*v ≤ q) :
    jointQ ≤ q := by
  have rim := h.2 u v q hu.le hu'.le hv.le hv'.le hq (by linarith) hr
  have aux : q/(1+q)*(u-v)^2 ≤ u^2+v^2-(1-q) := by linarith
  rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith : 0 < 1+q)] at aux
  have lo : 1-3*q^2 ≤ u^2+v^2 := by
    nlinarith only [aux,mul_le_mul_of_nonneg_left huv hq.le]
  have prod : (3*q+1)*(2*q^2+3*q-1) ≥ 0 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr u2) (sub_nonneg.mpr v2),
      mul_le_mul_of_nonneg_left lo (by linarith : 0 ≤ 1+q),
      (sq_le_sq₀ (mul_pos hu hv).le hq.le).mpr huv]
  have good : 0 ≤ 2*q^2+3*q-1 :=
    nonneg_of_mul_nonneg_right prod (by linarith : 0 < 3*q+1)
  unfold jointQ
  have hroot := Real.sq_sqrt (show (0 : ℝ) ≤ 17 by norm_num)
  nlinarith [Real.sqrt_nonneg 17]

end M827

theorem verifiedM827 (hM701 : M701) : M827 := by
  intro a b c d q hbox hq hthird hm
  rcases hbox with ⟨ha,hb,hc,hd,ha',hb',hc',hd'⟩
  have ha1 : 2 * a^2 ≤ 1+q := by
    have h := hm 0 1 (by decide)
    simp [signedHeights, fourHeights, M827.inner_xyz, rimRadius] at h
    nlinarith [Real.sq_sqrt (show 0 ≤ 1-a^2 by nlinarith)]
  have hb1 : 2 * b^2 ≤ 1+q := by
    have h := hm 2 3 (by decide)
    simp [signedHeights, fourHeights, M827.inner_xyz, rimRadius] at h
    nlinarith [Real.sq_sqrt (show 0 ≤ 1-b^2 by nlinarith)]
  have hc1 : 2 * c^2 ≤ 1+q := by
    have h := hm 4 5 (by decide)
    simp [signedHeights, fourHeights, M827.inner_xyz, rimRadius] at h
    nlinarith [Real.sq_sqrt (show 0 ≤ 1-c^2 by nlinarith)]
  have hd1 : 2 * d^2 ≤ 1+q := by
    have h := hm 6 7 (by decide)
    simp [signedHeights, fourHeights, M827.inner_xyz, rimRadius] at h
    nlinarith [Real.sq_sqrt (show 0 ≤ 1-d^2 by nlinarith)]
  have hac : a*c ≤ q := by
    simpa [signedHeights, fourHeights, M827.inner_xyz] using hm 0 4 (by decide)
  have hbd : b*d ≤ q := by
    simpa [signedHeights, fourHeights, M827.inner_xyz] using hm 2 6 (by decide)
  have hab : rimRadius a * rimRadius b - a*b ≤ q := by
    simpa [signedHeights, fourHeights, M827.inner_xyz, rimRadius, sub_eq_add_neg] using
      hm 0 2 (by decide)
  have hcd : rimRadius c * rimRadius d - c*d ≤ q := by
    simpa [signedHeights, fourHeights, M827.inner_xyz, rimRadius, sub_eq_add_neg] using
      hm 4 6 (by decide)
  -- At least one plane has product at most q, since ac · bd = ab · cd.
  by_cases h : a*b ≤ q
  · exact M827.bound hM701 ha hb ha' hb' hq hthird ha1 hb1 hab h
  · have h' : c*d ≤ q := by
      by_contra! hbad
      have lo : q*q < (a*b)*(c*d) :=
        (mul_lt_mul_of_pos_right (lt_of_not_ge h) hq).trans
          (mul_lt_mul_of_pos_left hbad (mul_pos ha hb))
      have hi := mul_le_mul hac hbd (mul_pos hb hd).le hq.le
      nlinarith only [lo,hi]
    exact M827.bound hM701 hc hd hc' hd' hq hthird hc1 hd1 hcd h'

end Sphere.Proofs
