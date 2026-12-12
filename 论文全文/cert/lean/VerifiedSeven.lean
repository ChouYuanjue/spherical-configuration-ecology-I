import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Section 10.7.3. The one-pair variation, with all edge multiplicities.
The proofs concern real inequalities, independent of the interval implementation. -/
namespace VerifiedSeven

def kernel (A B E α β P Z D N Y w : ℝ) :=
  A * max (P-w) 0 + B * max (Z-w) 0 + E * max (D-w) 0 -
  α * max (N-w) 0 - β * max (Y-w) 0

private lemma lo (t w D : ℝ) (h : w ≤ D) :
    max (t-w) 0 ≤ t-w + max (D-t) 0 := by
  exact max_le (by linarith [le_max_right (D-t) (0:ℝ)])
    (by linarith [le_max_left (D-t) (0:ℝ)])

private lemma negTerm (t w D x : ℝ) (hw : D < w) (hx : w < x) (ht : t ≤ x) :
    (x-D) * max (t-w) 0 ≤ (x-w) * max (t-D) 0 := by
  rcases le_total t w with h | h
  · rw [max_eq_right (sub_nonpos.mpr h), mul_zero]
    exact mul_nonneg (sub_nonneg.mpr hx.le) (le_max_right _ _)
  · rw [max_eq_left (sub_nonneg.mpr h), max_eq_left (sub_nonneg.mpr (hw.le.trans h))]
    linarith [mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr hw.le)]

private lemma posTerm (t w D x : ℝ) (hw : D < w) (hx : w < x) (ht : x ≤ t) :
    (x-w) * max (t-D) 0 ≤ (x-D) * max (t-w) 0 := by
  rw [max_eq_left (sub_nonneg.mpr ((hw.trans hx).le.trans ht)),
      max_eq_left (sub_nonneg.mpr (hx.le.trans ht))]
  linarith [mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr hw.le)]

/-- The lower bound (10.7.5) plus the ordering hypotheses imply the
pointwise sign on the entire real line, including coincident knots. -/
theorem kernel_sign (A B E α β P Z D N Y : ℝ)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (he : 0 ≤ E) (hn : 0 ≤ α) (hy : 0 ≤ β)
    (h0 : 0 ≤ A+B+E-α-β) (hp : max N Y ≤ P) (hz : max N Y ≤ Z)
    (strict : 0 < A*P+B*Z+E*D-α*N-β*Y - D*(A+B+E-α-β)
                 - α*max (D-N) 0 - β*max (D-Y) 0) :
    (∀ w, w ≤ D → 0 < kernel A B E α β P Z D N Y w) ∧
    (∀ w, 0 ≤ kernel A B E α β P Z D N Y w) := by
  have below (w : ℝ) (hw : w ≤ D) : 0 < kernel A B E α β P Z D N Y w := by
    unfold kernel
    linarith only [strict, mul_nonneg (sub_nonneg.mpr hw) h0,
      mul_le_mul_of_nonneg_left (le_max_left (P-w) (0:ℝ)) ha,
      mul_le_mul_of_nonneg_left (le_max_left (Z-w) (0:ℝ)) hb,
      mul_le_mul_of_nonneg_left (le_max_left (D-w) (0:ℝ)) he,
      mul_le_mul_of_nonneg_left (lo N w D hw) hn,
      mul_le_mul_of_nonneg_left (lo Y w D hw) hy]
  refine ⟨below, ?_⟩
  intro w
  rcases le_or_gt w D with hw | hw
  · exact (below w hw).le
  let x := max N Y
  rcases le_or_gt x w with hx | hx
  · unfold kernel
    rw [max_eq_right (sub_nonpos.mpr ((le_max_left N Y).trans hx)),
        max_eq_right (sub_nonpos.mpr ((le_max_right N Y).trans hx)),
        mul_zero, mul_zero, sub_zero, sub_zero]
    exact add_nonneg (add_nonneg (mul_nonneg ha (le_max_right _ _))
      (mul_nonneg hb (le_max_right _ _))) (mul_nonneg he (le_max_right _ _))
  · have k := mul_pos (sub_pos.mpr hx) (below D le_rfl)
    have h : 0 < (x-D)*kernel A B E α β P Z D N Y w := by
      unfold kernel at k ⊢
      rw [sub_self, max_self, mul_zero, add_zero] at k
      rw [max_eq_right (sub_nonpos.mpr hw.le), mul_zero, add_zero]
      linarith only [k, mul_le_mul_of_nonneg_left (posTerm P w D x hw hx hp) ha,
        mul_le_mul_of_nonneg_left (posTerm Z w D x hw hx hz) hb,
        mul_le_mul_of_nonneg_left (negTerm N w D x hw hx (le_max_left _ _)) hn,
        mul_le_mul_of_nonneg_left (negTerm Y w D x hw hx (le_max_right _ _)) hy]
    exact (pos_of_mul_pos_right h (sub_nonneg.mpr (hw.trans hx).le)).le

/-- The low moments computed using the individual edge velocities agree
with the formulas obtained from the first and second moment matrices. -/
theorem moments (a h y z r u v X T : ℝ) (hu : 0 < u)
    (sphere : X^2 + y^2 + u^2 = 1) :
    let A := 2*(-h+r*y/u)
    let B := 2*(z+y*v/u)
    let E := 2*(z-y*v/u)
    let α := 2*(h+r*y/u)
    let β := 4*y
    let P := -a*X+h*y+r*u
    let N := -a*X+h*y-r*u
    let Z := X*T-y*z+u*v
    let D := X*T-y*z-u*v
    let Y := 1-2*u^2
    let Fzz := 2*(r^2+u^2+v^2)
    let Fyy := 2*(h^2+y^2+z^2)
    let Fxy := 2*(-a*h+X*y-T*z)
    A+B+E-α-β = 2*(2*(z-y)-2*h) ∧
    A*P+B*Z+E*D-α*N-β*Y = 2*((Fzz-Fyy)*y-Fxy*X) := by
  dsimp only
  constructor
  · ring
  · field_simp
    linarith only [congrArg (fun q : ℝ => 4*y*u*q) sphere]

/-- Velocity signs and the zeroth moment bound at the geometric input. -/
theorem velocitySigns (h y z r u v : ℝ) (hu : 0 < u) (hv : 0 ≤ v) (hvu : v ≤ u)
    (hh : 0 ≤ h) (hy : 0 ≤ y) (hry : u*h ≤ r*y) (hk : h ≤ z-y) :
    0 ≤ 2*(-h+r*y/u) ∧ 0 ≤ 2*(z+y*v/u) ∧ 0 ≤ 2*(z-y*v/u) ∧
    0 ≤ 2*(h+r*y/u) ∧ 0 ≤ 4*y ∧ 0 ≤ 2*(2*(z-y)-2*h) := by
  have h1 : h ≤ r*y/u := (le_div_iff₀ hu).mpr (by rw [mul_comm h]; exact hry)
  have h2 : y*v/u ≤ y := (div_le_iff₀ hu).mpr (mul_le_mul_of_nonneg_left hvu hy)
  have h3 : 0 ≤ y*v/u := div_nonneg (mul_nonneg hy hv) hu.le
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- Full implication for the five moving edge types. -/
theorem onePair (a h y z r u v X T : ℝ)
    (hu : 0 < u) (hv : 0 ≤ v) (hvu : v ≤ u)
    (hh : 0 ≤ h) (hy : 0 ≤ y) (hry : u*h ≤ r*y) (hk : h ≤ z-y)
    (sphere : X^2 + y^2 + u^2 = 1) :
    let A := 2*(-h+r*y/u)
    let B := 2*(z+y*v/u)
    let E := 2*(z-y*v/u)
    let α := 2*(h+r*y/u)
    let β := 4*y
    let P := -a*X+h*y+r*u
    let N := -a*X+h*y-r*u
    let Z := X*T-y*z+u*v
    let D := X*T-y*z-u*v
    let Y := 1-2*u^2
    let Fzz := 2*(r^2+u^2+v^2)
    let Fyy := 2*(h^2+y^2+z^2)
    let Fxy := 2*(-a*h+X*y-T*z)
    max N Y ≤ P → max N Y ≤ Z →
    0 < 2*((Fzz-Fyy)*y-Fxy*X) - D*(2*(2*(z-y)-2*h))
      - α*max (D-N) 0 - β*max (D-Y) 0 →
    (∀ w, w ≤ D → 0 < kernel A B E α β P Z D N Y w) ∧
    (∀ w, 0 ≤ kernel A B E α β P Z D N Y w) := by
  dsimp only
  intro hp hz hs
  obtain ⟨ha,hb,he,hn,hy',h0⟩ := velocitySigns h y z r u v hu hv hvu hh hy hry hk
  obtain ⟨m0,m1⟩ := moments a h y z r u v X T hu sphere
  apply kernel_sign _ _ _ _ _ _ _ _ _ _ ha hb he hn hy' _ hp hz
  · rw [m0, m1]
    exact hs
  · rw [m0]
    exact h0

#print axioms onePair
#print axioms velocitySigns
#print axioms kernel_sign
#print axioms moments
end VerifiedSeven
