import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Chapter 12. Real inequalities for one affine upper bound after clipping.
    U₀ and U₁ stand for the values at v. The two estimates by secants
    and the interpolation estimate for V are explicit hypotheses.
    When H = l, the left endpoint is used, so t = 0. -/
namespace CutBound

noncomputable def left (σ l₀ l : ℝ) : ℝ := if 0 < σ then l₀ else l
noncomputable def correction (σ Lmax H : ℝ) : ℝ := max (-σ) 0 * max 0 (Lmax - H)

/-- Compare the interpolated linear term with its value at the unclipped L.
For a positive slope only the left clip needs care. For a nonpositive slope
the upper clip may require the additive correction. -/
theorem shiftBound (d c L Lmax l₀ l v H σ t : ℝ)
    (hv : v = max d (min c L)) (hdl : d ≤ l) (hlv : l ≤ v) (_hvH : v ≤ H)
    (hHc : H ≤ c) (hmax : L ≤ Lmax) (hbase : l₀ ≤ l)
    (hlow : L < d → l₀ ≤ L)
    (_ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hflat : H = l → t = 0)
    (hsec : v = (1-t)*l + t*H) :
    σ * ((1-t)*left σ l₀ l + t*H) ≤ σ*L + correction σ Lmax H := by
  by_cases hs : 0 < σ
  · have hleft : left σ l₀ l = l₀ := by simp [left, hs]
    have hc : correction σ Lmax H = 0 := by
      unfold correction
      rw [max_eq_right (neg_nonpos.mpr hs.le), zero_mul]
    rw [hleft, hc, add_zero]
    apply mul_le_mul_of_nonneg_left _ hs.le
    by_cases hLd : L < d
    · have hvd : v = d := by
        rw [hv, max_eq_left ((min_le_right c L).trans hLd.le)]
      have hvl : v = l := le_antisymm (hvd.le.trans hdl) hlv
      have hz : t * (H-l) = 0 := by linarith only [hsec, hvl]
      have ht : t = 0 := by
        rcases mul_eq_zero.mp hz with h | h
        · exact h
        · exact hflat (sub_eq_zero.mp h)
      rw [ht, sub_zero, one_mul, zero_mul, add_zero]
      exact hlow hLd
    · have hvL : v ≤ L := by
        rw [hv]
        exact max_le (le_of_not_gt hLd) (min_le_right c L)
      have hw := mul_le_mul_of_nonneg_left hbase (sub_nonneg.mpr ht1)
      linarith only [hw, hvL, hsec]
  · have hleft : left σ l₀ l = l := by simp [left, hs]
    have hσ : 0 ≤ -σ := neg_nonneg.mpr (le_of_not_gt hs)
    have hgap : L - v ≤ max 0 (Lmax - H) := by
      by_cases hcL : c < L
      · have hvC : c ≤ v := by
          rw [hv, min_eq_left hcL.le]
          exact le_max_right d c
        have hvH' : H ≤ v := hHc.trans hvC
        exact (sub_le_sub hmax hvH').trans (le_max_right _ _)
      · have hLv : L ≤ v := by
          rw [hv, min_eq_right (le_of_not_gt hcL)]
          exact le_max_right d L
        exact (sub_nonpos.mpr hLv).trans (le_max_left _ _)
    rw [hleft, ← hsec]
    unfold correction
    rw [max_eq_left hσ]
    linarith only [mul_le_mul_of_nonneg_left hgap hσ]

/-- Subtract a linear term at the two endpoints before taking a maximum.
The same estimate is used twice, once for each endpoint of the exponent range. -/
theorem endpointBound (U A B t σ ll H L C : ℝ)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hU : U ≤ (1-t)*A + t*B)
    (hshift : σ*((1-t)*ll + t*H) ≤ σ*L + C) :
    U ≤ σ*L + C + max (A-σ*ll) (B-σ*H) := by
  let M := max (A-σ*ll) (B-σ*H)
  have ha : A-σ*ll ≤ M := le_max_left _ _
  have hb : B-σ*H ≤ M := le_max_right _ _
  have h0 := mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr ht1)
  have h1 := mul_le_mul_of_nonneg_left hb ht0
  calc
    U ≤ (1-t)*A + t*B := hU
    _ = σ*((1-t)*ll + t*H) + ((1-t)*(A-σ*ll) + t*(B-σ*H)) := by ring
    _ ≤ σ*L + C + ((1-t)*M + t*M) := add_le_add hshift (add_le_add h0 h1)
    _ = σ*L + C + M := by ring

/-- The common affine upper bound, including the degenerate interval H = l. -/
theorem cutBound (d c L Lmax l₀ l v H σ t r A₀ B₀ A₁ B₁ U₀ U₁ V : ℝ)
    (hv : v = max d (min c L)) (hdl : d ≤ l) (hlv : l ≤ v) (_hvH : v ≤ H)
    (hHc : H ≤ c) (hmax : L ≤ Lmax) (hbase : l₀ ≤ l)
    (hlow : L < d → l₀ ≤ L)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hflat : H = l → t = 0)
    (hsec : v = (1-t)*l + t*H)
    (hU₀ : U₀ ≤ (1-t)*A₀ + t*B₀) (hU₁ : U₁ ≤ (1-t)*A₁ + t*B₁)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hV : V ≤ (1-r)*U₀ + r*U₁) :
    V ≤ σ*L + correction σ Lmax H
        + (1-r)*max (A₀-σ*left σ l₀ l) (B₀-σ*H)
        + r*max (A₁-σ*left σ l₀ l) (B₁-σ*H) := by
  have hw := shiftBound d c L Lmax l₀ l v H σ t hv hdl hlv _hvH hHc hmax hbase
    hlow ht0 ht1 hflat hsec
  have h0 := endpointBound U₀ A₀ B₀ t σ _ H L _ ht0 ht1 hU₀ hw
  have h1 := endpointBound U₁ A₁ B₁ t σ _ H L _ ht0 ht1 hU₁ hw
  apply le_trans hV
  exact le_trans (add_le_add
    (mul_le_mul_of_nonneg_left h0 (sub_nonneg.mpr hr1))
    (mul_le_mul_of_nonneg_left h1 hr0)) (le_of_eq (by ring))

end CutBound

#print axioms CutBound.shiftBound
#print axioms CutBound.endpointBound
#print axioms CutBound.cutBound
