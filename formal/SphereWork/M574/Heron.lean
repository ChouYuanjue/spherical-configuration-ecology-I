import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases
import Mathlib.Analysis.SpecialFunctions.Sqrt

noncomputable section

open scoped BigOperators

namespace Sphere.Work.M574.Heron

/-! ## Heron factorization and degenerate-triangle classification -/

/-- The Heron product `16 * area^2` as a polynomial in the squared side lengths. -/
lemma heron_prod_eq (a b c : ℝ) :
    (a + b + c) * (-a + b + c) * (a - b + c) * (a + b - c) =
      2 * (a^2 * b^2 + b^2 * c^2 + c^2 * a^2) - (a^4 + b^4 + c^4) := by
  ring

/-- Over the nonnegative reals, vanishing of the Heron product means that one
of the three lengths is the sum of the other two. -/
lemma eq_add_of_heron_zero {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hpos : 0 < a^2 + b^2 + c^2)
    (hzero : 2 * (a^2 * b^2 + b^2 * c^2 + c^2 * a^2) - (a^4 + b^4 + c^4) = 0) :
    a = b + c ∨ b = a + c ∨ c = a + b := by
  have hprod : (a + b + c) * (-a + b + c) * (a - b + c) * (a + b - c) = 0 := by
    rw [heron_prod_eq, hzero]
  rcases mul_eq_zero.mp hprod with h123 | hD
  · rcases mul_eq_zero.mp h123 with h12 | hC
    · rcases mul_eq_zero.mp h12 with hA | hB
      · exfalso
        nlinarith [ha, hb, hc]
      · left; linarith
    · right; left; linarith
  · right; right; linarith

/-- With `a^2+b^2+c^2 = 6` and `a^4+b^4+c^4 = 18`, the Heron product vanishes. -/
lemma heron_zero_of_sum_sq_four {a b c : ℝ}
    (h2 : a^2 + b^2 + c^2 = 6) (h4 : a^4 + b^4 + c^4 = 18) :
    2 * (a^2 * b^2 + b^2 * c^2 + c^2 * a^2) - (a^4 + b^4 + c^4) = 0 := by
  have hsq : (a^2 + b^2 + c^2)^2 =
      a^4 + b^4 + c^4 + 2 * (a^2*b^2 + b^2*c^2 + c^2*a^2) := by ring
  rw [h2, h4] at hsq
  linarith

/-- The special values `sum l_i^2 = 6`, `sum l_i^4 = 18` force a degenerate
triangle relation among the nonnegative `l_i`. -/
lemma eq_add_of_sum_sq_four {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h2 : a^2 + b^2 + c^2 = 6) (h4 : a^4 + b^4 + c^4 = 18) :
    a = b + c ∨ b = a + c ∨ c = a + b := by
  refine eq_add_of_heron_zero ha hb hc ?_ (heron_zero_of_sum_sq_four h2 h4)
  nlinarith

/-- Exact classification of a triple `A` with zero sum, squared norm `6`, and
entries at least `-2`: the three `sqrt (A_i + 2)` form a degenerate triangle. -/
lemma hermite_ell_eq_add (A : Fin 3 → ℝ)
    (hsum : A 0 + A 1 + A 2 = 0)
    (hnorm : A 0^2 + A 1^2 + A 2^2 = 6)
    (hmin : ∀ i, -2 ≤ A i) :
    Real.sqrt (A 0 + 2) = Real.sqrt (A 1 + 2) + Real.sqrt (A 2 + 2) ∨
    Real.sqrt (A 1 + 2) = Real.sqrt (A 0 + 2) + Real.sqrt (A 2 + 2) ∨
    Real.sqrt (A 2 + 2) = Real.sqrt (A 0 + 2) + Real.sqrt (A 1 + 2) := by
  have h0 : 0 ≤ A 0 + 2 := by linarith [hmin 0]
  have h1 : 0 ≤ A 1 + 2 := by linarith [hmin 1]
  have h2 : 0 ≤ A 2 + 2 := by linarith [hmin 2]
  have hs0 : (Real.sqrt (A 0 + 2))^2 = A 0 + 2 := Real.sq_sqrt h0
  have hs1 : (Real.sqrt (A 1 + 2))^2 = A 1 + 2 := Real.sq_sqrt h1
  have hs2 : (Real.sqrt (A 2 + 2))^2 = A 2 + 2 := Real.sq_sqrt h2
  have hsqsum : (Real.sqrt (A 0 + 2))^2 + (Real.sqrt (A 1 + 2))^2 +
      (Real.sqrt (A 2 + 2))^2 = 6 := by
    rw [hs0, hs1, hs2]; linarith
  have hfour : (Real.sqrt (A 0 + 2))^4 + (Real.sqrt (A 1 + 2))^4 +
      (Real.sqrt (A 2 + 2))^4 = 18 := by
    have e : ∀ x : ℝ, x^4 = (x^2)^2 := fun x => by ring
    rw [e, e, e, hs0, hs1, hs2]
    nlinarith
  exact eq_add_of_sum_sq_four (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    hsqsum hfour

/-! ## The second-order Heron remainder lemma -/

/-- If `c = a + b` and the square roots `x_m = sqrt (l_m^2 + 2 R_m)` satisfy
`x_c = x_a + x_b` together with `R_c ≤ R_a + R_b`, then either all remainders
vanish, or one of `a,b` vanishes and the two adjacent remainders coincide. -/
lemma heron_remainder_case {a b c Ra Rb Rc xa xb xc : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h2 : a^2 + b^2 + c^2 = 6)
    (hca : c ≤ a + b)
    (hRa : 0 ≤ Ra) (hRb : 0 ≤ Rb)
    (hRcle : Rc ≤ Ra + Rb)
    (hxa : xa^2 = a^2 + 2*Ra) (hxb : xb^2 = b^2 + 2*Rb) (hxc : xc^2 = c^2 + 2*Rc)
    (hxa0 : 0 ≤ xa) (hxb0 : 0 ≤ xb) (hxc0 : 0 ≤ xc)
    (hxadd : xc = xa + xb) :
    (Ra = 0 ∧ Rb = 0 ∧ Rc = 0) ∨
    (a = 0 ∧ Ra = 0 ∧ Rb = Rc) ∨
    (b = 0 ∧ Rb = 0 ∧ Ra = Rc) := by
  -- First compare `xc^2` with `(xa+xb)^2` using `c ≤ a+b` and `Rc ≤ Ra+Rb`.
  have hle1 : xc^2 ≤ (a + b)^2 + 2 * (Ra + Rb) := by
    rw [hxc]
    nlinarith [sq_nonneg c, hc, hca, hRcle]
  have hle2 : (a + b)^2 + 2 * (Ra + Rb) ≤ (xa + xb)^2 := by
    have hprod : (a*b)^2 ≤ xa^2 * xb^2 := by
      rw [hxa, hxb]
      nlinarith [mul_nonneg (sq_nonneg a) hRb, mul_nonneg (sq_nonneg b) hRa,
        mul_nonneg hRa hRb]
    have hab : a * b ≤ xa * xb := by
      have hab0 : 0 ≤ a * b := mul_nonneg ha hb
      have hxab0 : 0 ≤ xa * xb := mul_nonneg hxa0 hxb0
      nlinarith [sq_nonneg (a*b), sq_nonneg (xa*xb), hprod]
    have hsum : (xa + xb)^2 = xa^2 + xb^2 + 2 * (xa * xb) := by ring
    have hsum2 : (a + b)^2 = a^2 + b^2 + 2 * (a * b) := by ring
    rw [hsum, hsum2, hxa, hxb]
    linarith
  have heq2 : xc^2 = (xa + xb)^2 := by
    rw [hxadd]
  have hle2' : (a + b)^2 + 2 * (Ra + Rb) ≤ xc^2 := by
    rw [heq2]; exact hle2
  have heq1 : xc^2 = (a + b)^2 + 2 * (Ra + Rb) := le_antisymm hle1 hle2'
  -- Equality in `xc^2 ≤ (a+b)^2 + 2(Ra+Rb)` forces `c = a+b` and `Rc = Ra+Rb`.
  have hsum_zero : (a + b)^2 - c^2 + 2 * (Ra + Rb - Rc) = 0 := by
    rw [hxc] at heq1
    linarith
  have hD1_nonneg : 0 ≤ (a + b)^2 - c^2 := by
    have hfac : (a + b)^2 - c^2 = (a + b - c) * (a + b + c) := by ring
    rw [hfac]
    exact mul_nonneg (by linarith) (by linarith)
  have hD2_nonneg : 0 ≤ 2 * (Ra + Rb - Rc) := by linarith
  have hD1_zero : (a + b)^2 - c^2 = 0 := by linarith
  have hc_eq : c = a + b := by
    have hfac : (a + b - c) * (a + b + c) = 0 := by
      rw [← show (a + b)^2 - c^2 = (a + b - c) * (a + b + c) by ring]
      exact hD1_zero
    rcases mul_eq_zero.mp hfac with h | h
    · linarith
    · exfalso
      have hc0 : c = 0 := by linarith
      have ha0 : a = 0 := by linarith
      have hb0 : b = 0 := by linarith
      rw [ha0, hb0, hc0] at h2
      norm_num at h2
  have hRc_eq : Rc = Ra + Rb := by
    rw [hc_eq] at hsum_zero
    linarith
  -- Equality in the second inequality gives `xa * xb = a * b`.
  have hxeq : xa * xb = a * b := by
    have h : (a + b)^2 + 2 * (Ra + Rb) = xa^2 + xb^2 + 2 * xa * xb := by
      have h' := heq2
      rw [heq1] at h'
      rw [show (xa + xb)^2 = xa^2 + xb^2 + 2 * xa * xb by ring] at h'
      exact h'
    have h' : (a + b)^2 + 2 * (Ra + Rb) = xa^2 + xb^2 + 2 * a * b := by
      rw [hxa, hxb]; ring
    linarith
  have hprodeq : (a^2 + 2*Ra) * (b^2 + 2*Rb) = (a*b)^2 := by
    rw [← hxa, ← hxb, ← hxeq]; ring
  have hkey : a^2 * Rb + b^2 * Ra + 2 * Ra * Rb = 0 := by
    have h := hprodeq
    ring_nf at h
    linarith
  have hterm1 : a^2 * Rb = 0 := by
    nlinarith [hkey, mul_nonneg (sq_nonneg a) hRb,
      mul_nonneg (sq_nonneg b) hRa, mul_nonneg hRa hRb]
  have hterm2 : b^2 * Ra = 0 := by
    nlinarith [hkey, mul_nonneg (sq_nonneg a) hRb,
      mul_nonneg (sq_nonneg b) hRa, mul_nonneg hRa hRb]
  by_cases ha0 : a = 0
  · have hbpos : 0 < b := by
      rcases eq_or_lt_of_le hb with hb0 | hbpos
      · have hc0 : c = 0 := by linarith
        have : (0:ℝ)^2 + (0:ℝ)^2 + (0:ℝ)^2 = 6 := by
          simpa [ha0, hb0, hc0] using h2
        norm_num at this
      · exact hbpos
    have hRa0 : Ra = 0 :=
      (mul_eq_zero.mp hterm2).resolve_left (pow_ne_zero 2 hbpos.ne')
    right; left
    refine ⟨ha0, hRa0, ?_⟩
    rw [hRc_eq, hRa0]
    ring
  · by_cases hb0 : b = 0
    · have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      have hRb0 : Rb = 0 :=
        (mul_eq_zero.mp hterm1).resolve_left (pow_ne_zero 2 hapos.ne')
      right; right
      refine ⟨hb0, hRb0, ?_⟩
      rw [hRc_eq, hRb0]
      ring
    · have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      have hbpos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
      have hRb0 : Rb = 0 := (mul_eq_zero.mp hterm1).resolve_left (pow_ne_zero 2 hapos.ne')
      have hRa0 : Ra = 0 := (mul_eq_zero.mp hterm2).resolve_left (pow_ne_zero 2 hbpos.ne')
      left
      refine ⟨hRa0, hRb0, ?_⟩
      rw [hRc_eq, hRa0, hRb0]
      ring

/-- The three possible orderings of the degenerate triangle relation, with the
corresponding remainder inequality, all reduce to the same classification. -/
lemma heron_remainder_classification {a b c Ra Rb Rc xa xb xc : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h2 : a^2 + b^2 + c^2 = 6)
    (hHeron : a = b + c ∨ b = a + c ∨ c = a + b)
    (hRa : 0 ≤ Ra) (hRb : 0 ≤ Rb) (hRc : 0 ≤ Rc)
    (hxa : xa^2 = a^2 + 2*Ra) (hxb : xb^2 = b^2 + 2*Rb) (hxc : xc^2 = c^2 + 2*Rc)
    (hxa0 : 0 ≤ xa) (hxb0 : 0 ≤ xb) (hxc0 : 0 ≤ xc)
    (hk : (xa = xb + xc ∧ Ra ≤ Rb + Rc) ∨
          (xb = xa + xc ∧ Rb ≤ Ra + Rc) ∨
          (xc = xa + xb ∧ Rc ≤ Ra + Rb)) :
    (Ra = 0 ∧ Rb = 0 ∧ Rc = 0) ∨
    (a = 0 ∧ Ra = 0 ∧ Rb = Rc) ∨
    (b = 0 ∧ Rb = 0 ∧ Ra = Rc) ∨
    (c = 0 ∧ Rc = 0 ∧ Ra = Rb) := by
  have h2' : b^2 + c^2 + a^2 = 6 := by
    rw [show b^2+c^2+a^2 = a^2+b^2+c^2 by ring]; exact h2
  have h2'' : a^2 + c^2 + b^2 = 6 := by
    rw [show a^2+c^2+b^2 = a^2+b^2+c^2 by ring]; exact h2
  rcases hk with ⟨hx, hR⟩ | ⟨hx, hR⟩ | ⟨hx, hR⟩
  · -- xa = xb + xc, Ra ≤ Rb + Rc; `a` is the sum index
    have ha_le : a ≤ b + c := by
      rcases hHeron with h | h | h <;> linarith
    have h := heron_remainder_case hb hc ha h2' ha_le hRb hRc hR
      hxb hxc hxa hxb0 hxc0 hxa0 hx
    rcases h with h | h | h
    · left; exact ⟨h.2.2, h.1, h.2.1⟩
    · right; right; left; exact ⟨h.1, h.2.1, h.2.2.symm⟩
    · right; right; right; exact ⟨h.1, h.2.1, h.2.2.symm⟩
  · -- xb = xa + xc, Rb ≤ Ra + Rc; `b` is the sum index
    have hb_le : b ≤ a + c := by
      rcases hHeron with h | h | h <;> linarith
    have h := heron_remainder_case ha hc hb h2'' hb_le hRa hRc hR
      hxa hxc hxb hxa0 hxc0 hxb0 hx
    rcases h with h | h | h
    · left; exact ⟨h.1, h.2.2, h.2.1⟩
    · right; left; exact ⟨h.1, h.2.1, h.2.2.symm⟩
    · right; right; right; exact h
  · -- xc = xa + xb, Rc ≤ Ra + Rb; `c` is the sum index
    have hc_le : c ≤ a + b := by
      rcases hHeron with h | h | h <;> linarith
    have h := heron_remainder_case ha hb hc h2 hc_le hRa hRb hR hxa hxb hxc hxa0 hxb0 hxc0 hx
    rcases h with h | h | h
    · left; exact h
    · right; left; exact h
    · right; right; left; exact h

/-- At least two of the three combinations `R_j + R_k - R_i` vanish. -/
lemma at_least_two_sigma_zero {a b c Ra Rb Rc xa xb xc : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h2 : a^2 + b^2 + c^2 = 6)
    (hHeron : a = b + c ∨ b = a + c ∨ c = a + b)
    (hRa : 0 ≤ Ra) (hRb : 0 ≤ Rb) (hRc : 0 ≤ Rc)
    (hxa : xa^2 = a^2 + 2*Ra) (hxb : xb^2 = b^2 + 2*Rb) (hxc : xc^2 = c^2 + 2*Rc)
    (hxa0 : 0 ≤ xa) (hxb0 : 0 ≤ xb) (hxc0 : 0 ≤ xc)
    (hk : (xa = xb + xc ∧ Ra ≤ Rb + Rc) ∨
          (xb = xa + xc ∧ Rb ≤ Ra + Rc) ∨
          (xc = xa + xb ∧ Rc ≤ Ra + Rb)) :
    (Rb + Rc - Ra = 0 ∧ Ra + Rc - Rb = 0) ∨
    (Rb + Rc - Ra = 0 ∧ Ra + Rb - Rc = 0) ∨
    (Ra + Rc - Rb = 0 ∧ Ra + Rb - Rc = 0) := by
  have h := heron_remainder_classification ha hb hc h2 hHeron hRa hRb hRc
    hxa hxb hxc hxa0 hxb0 hxc0 hk
  rcases h with h | h | h | h
  · left; exact ⟨by linarith [h.1,h.2.1,h.2.2], by linarith [h.1,h.2.1,h.2.2]⟩
  · right; right
    exact ⟨by linarith [h.1,h.2.1,h.2.2], by linarith [h.1,h.2.1,h.2.2]⟩
  · right; left
    exact ⟨by linarith [h.1,h.2.1,h.2.2], by linarith [h.1,h.2.1,h.2.2]⟩
  · left
    exact ⟨by linarith [h.1,h.2.1,h.2.2], by linarith [h.1,h.2.1,h.2.2]⟩

lemma max_abs_eq_sum_abs (d0 d1 d2 : ℝ) (h : d0 + d1 + d2 = 0) :
    (|d0| = |d1| + |d2|) ∨ (|d1| = |d0| + |d2|) ∨ (|d2| = |d0| + |d1|) := by
  rcases le_total 0 d0 with h0 | h0 <;>
  rcases le_total 0 d1 with h1 | h1 <;>
  rcases le_total 0 d2 with h2 | h2 <;>
  simp only [abs_of_nonneg, abs_of_nonpos, h0, h1, h2]
  all_goals first
    | (left; linarith)
    | (right; left; linarith)
    | (right; right; linarith)

/-- Scaling-limit Heron classification in `Fin 3` coordinates: under the
relations `D_i^2 = 4/3 (A_i + 2 + 2 R_i)`, `sum A = 0`, `sum A^2 = 6`,
`A_i ≥ -2`, `R_i ≥ 0`, `sum D = 0`, and the triangle inequalities for `R`,
at least two of the three quantities `R_j + R_k - R_i` vanish. -/
lemma heron_limit_classification (A R D : Fin 3 → ℝ)
    (hAsum : ∑ i, A i = 0)
    (hAnorm : ∑ i, (A i)^2 = 6)
    (hAmin : ∀ i, -2 ≤ A i)
    (hRnonneg : ∀ i, 0 ≤ R i)
    (hDsum : ∑ i, D i = 0)
    (hRD : ∀ i, (D i)^2 = (4/3) * (A i + 2 + 2 * R i))
    (hRtri : R 0 ≤ R 1 + R 2 ∧ R 1 ≤ R 0 + R 2 ∧ R 2 ≤ R 0 + R 1) :
    (R 1 + R 2 - R 0 = 0 ∧ R 0 + R 2 - R 1 = 0) ∨
    (R 1 + R 2 - R 0 = 0 ∧ R 0 + R 1 - R 2 = 0) ∨
    (R 0 + R 2 - R 1 = 0 ∧ R 0 + R 1 - R 2 = 0) := by
  have hA_sum3 : A 0 + A 1 + A 2 = 0 := by
    simpa [Fin.sum_univ_three] using hAsum
  have hA_norm3 : A 0^2 + A 1^2 + A 2^2 = 6 := by
    simpa [Fin.sum_univ_three] using hAnorm
  have hD_sum3 : D 0 + D 1 + D 2 = 0 := by
    simpa [Fin.sum_univ_three] using hDsum
  let l0 := Real.sqrt (A 0 + 2)
  let l1 := Real.sqrt (A 1 + 2)
  let l2 := Real.sqrt (A 2 + 2)
  have hl0 : 0 ≤ l0 := Real.sqrt_nonneg _
  have hl1 : 0 ≤ l1 := Real.sqrt_nonneg _
  have hl2 : 0 ≤ l2 := Real.sqrt_nonneg _
  have hs0 : l0^2 = A 0 + 2 := Real.sq_sqrt (by linarith [hAmin 0])
  have hs1 : l1^2 = A 1 + 2 := Real.sq_sqrt (by linarith [hAmin 1])
  have hs2 : l2^2 = A 2 + 2 := Real.sq_sqrt (by linarith [hAmin 2])
  have hHeron : l0 = l1 + l2 ∨ l1 = l0 + l2 ∨ l2 = l0 + l1 := by
    simpa [l0, l1, l2] using hermite_ell_eq_add A hA_sum3 hA_norm3 hAmin
  have h2ell : l0^2 + l1^2 + l2^2 = 6 := by
    rw [hs0, hs1, hs2]; linarith
  let x0 := (Real.sqrt 3 / 2) * |D 0|
  let x1 := (Real.sqrt 3 / 2) * |D 1|
  let x2 := (Real.sqrt 3 / 2) * |D 2|
  have hcpos : 0 < Real.sqrt 3 / 2 := by positivity
  have hx0 : 0 ≤ x0 := mul_nonneg hcpos.le (abs_nonneg _)
  have hx1 : 0 ≤ x1 := mul_nonneg hcpos.le (abs_nonneg _)
  have hx2 : 0 ≤ x2 := mul_nonneg hcpos.le (abs_nonneg _)
  have hcoef : (Real.sqrt 3 / 2)^2 * (4/3) = 1 := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
    norm_num
  have hx0sq : x0^2 = l0^2 + 2 * R 0 := by
    simp only [x0]
    rw [mul_pow, sq_abs, hRD 0, hs0]
    calc (Real.sqrt 3 / 2)^2 * (4 / 3 * (A 0 + 2 + 2 * R 0))
        = ((Real.sqrt 3 / 2)^2 * (4/3)) * (A 0 + 2 + 2 * R 0) := by ring
      _ = A 0 + 2 + 2 * R 0 := by rw [hcoef, one_mul]
      _ = (A 0 + 2) + 2 * R 0 := by ring
  have hx1sq : x1^2 = l1^2 + 2 * R 1 := by
    simp only [x1]
    rw [mul_pow, sq_abs, hRD 1, hs1]
    calc (Real.sqrt 3 / 2)^2 * (4 / 3 * (A 1 + 2 + 2 * R 1))
        = ((Real.sqrt 3 / 2)^2 * (4/3)) * (A 1 + 2 + 2 * R 1) := by ring
      _ = A 1 + 2 + 2 * R 1 := by rw [hcoef, one_mul]
      _ = (A 1 + 2) + 2 * R 1 := by ring
  have hx2sq : x2^2 = l2^2 + 2 * R 2 := by
    simp only [x2]
    rw [mul_pow, sq_abs, hRD 2, hs2]
    calc (Real.sqrt 3 / 2)^2 * (4 / 3 * (A 2 + 2 + 2 * R 2))
        = ((Real.sqrt 3 / 2)^2 * (4/3)) * (A 2 + 2 + 2 * R 2) := by ring
      _ = A 2 + 2 + 2 * R 2 := by rw [hcoef, one_mul]
      _ = (A 2 + 2) + 2 * R 2 := by ring
  have hxmax : x0 = x1 + x2 ∨ x1 = x0 + x2 ∨ x2 = x0 + x1 := by
    rcases max_abs_eq_sum_abs (D 0) (D 1) (D 2) hD_sum3 with h | h | h
    · left; simp only [x0, x1, x2, h]; ring
    · right; left; simp only [x0, x1, x2, h]; ring
    · right; right; simp only [x0, x1, x2, h]; ring
  have hk : (x0 = x1 + x2 ∧ R 0 ≤ R 1 + R 2) ∨
      (x1 = x0 + x2 ∧ R 1 ≤ R 0 + R 2) ∨
      (x2 = x0 + x1 ∧ R 2 ≤ R 0 + R 1) := by
    rcases hxmax with hx | hx | hx
    · left; exact ⟨hx, hRtri.1⟩
    · right; left; exact ⟨hx, hRtri.2.1⟩
    · right; right; exact ⟨hx, hRtri.2.2⟩
  have h := at_least_two_sigma_zero hl0 hl1 hl2 h2ell hHeron
    (hRnonneg 0) (hRnonneg 1) (hRnonneg 2)
    hx0sq hx1sq hx2sq hx0 hx1 hx2 hk
  -- the conclusion of `at_least_two_sigma_zero` is exactly in terms of R 0,R 1,R 2
  simpa [l0, l1, l2] using h


end Sphere.Work.M574.Heron
