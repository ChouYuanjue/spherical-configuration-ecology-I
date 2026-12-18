import SphereWork.M818.OddSecondVar
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Positivity of the block quadratic form `Qlin` (M818 glue)

This file proves the purely algebraic positivity step: if the frequency-1
block entries satisfy `P1 > 0` and `P1*R1 - Q1^2 > 0`, if the frequency-3
entry `X3 = bX3 q G H` is positive, and if the height stationarity relation
`L = bL q G = 0` holds, then `Qlin q G H u w ≥ 0` for every anti-periodic
pair `(u,w)`, with equality exactly on the frequency-3 null directions
`a3 = √q d3`, `b3 = -√q c3` and vanishing frequency-1 coefficients.
By `freq3_null_iff_rotational`, these are precisely the horizontal rigid
rotations, so any non-rotational odd velocity gives strict positivity.
-/

noncomputable section
open scoped RealInnerProductSpace BigOperators
open Sphere Sphere.Tasks
open Sphere.Proofs.M818Work.OddGeom

namespace Sphere.Proofs.M818Work.OddGeom

open Sphere.Proofs.M818M1

lemma M1_cc3_eq_cos3 (j : Fin 8) :
    Sphere.Proofs.M818M1.cc3 j = Real.cos (3 * ang j) := by
  rw [cos_three_ang]
  fin_cases j <;> simp [Sphere.Proofs.M818M1.cc3, Sphere.Proofs.M818M1.rr, cosTab]

lemma M1_ss3_eq_sin3 (j : Fin 8) :
    Sphere.Proofs.M818M1.ss3 j = Real.sin (3 * ang j) := by
  rw [sin_three_ang]
  fin_cases j <;> simp [Sphere.Proofs.M818M1.ss3, Sphere.Proofs.M818M1.rr, sinTab]

lemma antiPeriodic_repr_M1 {u : Fin 8 → ℝ} (hu : ∀ j, u (sh4 j) = - u j) :
    u = fun j => fc1 u * Sphere.Proofs.M818M1.cc j
      + fs1 u * Sphere.Proofs.M818M1.ss j
      + fc3 u * Sphere.Proofs.M818M1.cc3 j
      + fs3 u * Sphere.Proofs.M818M1.ss3 j := by
  funext j
  rw [antiPeriodic_repr u hu j]
  simp only [cos_eq_cc, sin_eq_ss, M1_cc3_eq_cos3, M1_ss3_eq_sin3]

/-- The block expansion of `Qlin` for an anti-periodic coefficient pair. -/
theorem Qlin_eq_blocks {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hqpos : 0 < q)
    (G H : Fin 5 → ℝ) {u w : Fin 8 → ℝ}
    (hu : ∀ j, u (sh4 j) = - u j) (hw : ∀ j, w (sh4 j) = - w j) :
    Qlin q G H u w =
      P1 q G H * (fc1 u ^ 2 + fs1 u ^ 2)
        + R1 q G H * (fc1 w ^ 2 + fs1 w ^ 2)
        + 2 * Q1 q G H * (fs1 u * fc1 w - fc1 u * fs1 w)
      + P3 q G H * (fc3 u ^ 2 + fs3 u ^ 2)
        + R3 q G H * (fc3 w ^ 2 + fs3 w ^ 2)
        + 2 * Q3 q G H * (fs3 u * fc3 w - fc3 u * fs3 w) := by
  have hu' := antiPeriodic_repr_M1 hu
  have hw' := antiPeriodic_repr_M1 hw
  conv_lhs => rw [hu', hw']
  exact Qlin_blocks q hq0 hq1 hqpos G H
    (fc1 u) (fs1 u) (fc1 w) (fs1 w) (fc3 u) (fs3 u) (fc3 w) (fs3 w)

/-- Two-dimensional positive-definite binary form. -/
lemma binary_form_nonneg {P R Q a b : ℝ} (hP : 0 < P) (hD : 0 < P * R - Q ^ 2) :
    0 ≤ P * a ^ 2 + R * b ^ 2 - 2 * Q * a * b := by
  have h : P * (P * a ^ 2 + R * b ^ 2 - 2 * Q * a * b)
      = (P * a - Q * b) ^ 2 + (P * R - Q ^ 2) * b ^ 2 := by ring
  have hpos : 0 ≤ P * (P * a ^ 2 + R * b ^ 2 - 2 * Q * a * b) := by
    rw [h]
    exact add_nonneg (sq_nonneg _) (mul_nonneg hD.le (sq_nonneg _))
  nlinarith [hpos, hP]

lemma binary_form_eq_zero {P R Q a b : ℝ} (hP : 0 < P) (hD : 0 < P * R - Q ^ 2) :
    P * a ^ 2 + R * b ^ 2 - 2 * Q * a * b = 0 ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro h0
    have h : P * (P * a ^ 2 + R * b ^ 2 - 2 * Q * a * b)
        = (P * a - Q * b) ^ 2 + (P * R - Q ^ 2) * b ^ 2 := by ring
    rw [h0, mul_zero] at h
    have h1 : (P * a - Q * b) ^ 2 = 0 := by
      have hb : 0 ≤ (P * R - Q ^ 2) * b ^ 2 := mul_nonneg hD.le (sq_nonneg b)
      have hs : 0 ≤ (P * a - Q * b) ^ 2 := sq_nonneg _
      linarith
    have h2 : (P * R - Q ^ 2) * b ^ 2 = 0 := by
      have hb : 0 ≤ (P * R - Q ^ 2) * b ^ 2 := mul_nonneg hD.le (sq_nonneg b)
      have hs : 0 ≤ (P * a - Q * b) ^ 2 := sq_nonneg _
      linarith
    have hb0 : b ^ 2 = 0 := by
      rcases mul_eq_zero.mp h2 with h | h
      · linarith
      · exact h
    have hb : b = 0 := by nlinarith [sq_nonneg b]
    have hlin : P * a - Q * b = 0 := by nlinarith [sq_nonneg (P * a - Q * b)]
    have ha : a = 0 := by rw [hb] at hlin; nlinarith
    exact ⟨ha, hb⟩
  · rintro ⟨rfl, rfl⟩
    ring

lemma mode3_eq {q X3 a3 b3 c3 d3 : ℝ} (hq : 0 ≤ q) :
    (4 * X3) * (a3 ^ 2 + b3 ^ 2) + (4 * q * X3) * (c3 ^ 2 + d3 ^ 2)
      + 2 * (4 * Real.sqrt q * X3) * (b3 * c3 - a3 * d3)
    = 4 * X3 * ((a3 - Real.sqrt q * d3) ^ 2
        + (b3 + Real.sqrt q * c3) ^ 2) := by
  have hs : Real.sqrt q ^ 2 = q := Real.sq_sqrt hq
  ring_nf
  rw [hs]
  ring

/-- Strict positivity of `Qlin` from the block inequalities. -/
theorem Qlin_pos_of_blocks {q : ℝ} (hqpos : 0 < q) (hq1 : q < 1)
    (G H : Fin 5 → ℝ) {u w : Fin 8 → ℝ}
    (hu : ∀ j, u (sh4 j) = - u j) (hw : ∀ j, w (sh4 j) = - w j)
    (hP1 : 0 < P1 q G H)
    (hD1 : 0 < P1 q G H * R1 q G H - (Q1 q G H) ^ 2)
    (hX3 : 0 < bX3 q G H) (hL : bL q G = 0)
    (hnonrot : ¬ ∃ c b : ℝ, mkVel q u w = c • vRotX q + b • vRotY q) :
    0 < Qlin q G H u w := by
  set a1 := fc1 u with ha1def
  set b1 := fs1 u with hb1def
  set c1 := fc1 w with hc1def
  set d1 := fs1 w with hd1def
  set a3 := fc3 u with ha3def
  set b3 := fs3 u with hb3def
  set c3 := fc3 w with hc3def
  set d3 := fs3 w with hd3def
  let M1 : ℝ := P1 q G H * (a1 ^ 2 + b1 ^ 2) + R1 q G H * (c1 ^ 2 + d1 ^ 2)
    + 2 * Q1 q G H * (b1 * c1 - a1 * d1)
  let M3 : ℝ := P3 q G H * (a3 ^ 2 + b3 ^ 2) + R3 q G H * (c3 ^ 2 + d3 ^ 2)
    + 2 * Q3 q G H * (b3 * c3 - a3 * d3)
  have hQ := Qlin_eq_blocks hqpos.le hq1.le hqpos G H hu hw
  have hQ' : Qlin q G H u w = M1 + M3 := by
    rw [hQ]
    simp only [M1, M3]
    ring
  have hPR : 0 < P1 q G H * R1 q G H := by
    have h : P1 q G H * R1 q G H
        = (P1 q G H * R1 q G H - (Q1 q G H) ^ 2) + (Q1 q G H) ^ 2 := by ring
    rw [h]
    have hsq := sq_nonneg (Q1 q G H)
    linarith
  have hR1 : 0 < R1 q G H := pos_of_mul_pos_right hPR hP1.le
  have hm1a : 0 ≤ P1 q G H * a1 ^ 2 + R1 q G H * d1 ^ 2
      - 2 * Q1 q G H * a1 * d1 := binary_form_nonneg hP1 hD1
  have hm1b : 0 ≤ P1 q G H * b1 ^ 2 + R1 q G H * c1 ^ 2
      + 2 * Q1 q G H * b1 * c1 := by
    have h := binary_form_nonneg (P := P1 q G H) (R := R1 q G H)
      (Q := -(Q1 q G H)) (a := b1) (b := c1) hP1 (by simpa [sq] using hD1)
    simpa [sq] using h
  have hM1eq : M1 = (P1 q G H * a1 ^ 2 + R1 q G H * d1 ^ 2
        - 2 * Q1 q G H * a1 * d1)
      + (P1 q G H * b1 ^ 2 + R1 q G H * c1 ^ 2
        + 2 * Q1 q G H * b1 * c1) := by
    simp only [M1]; ring
  have hm1 : 0 ≤ M1 := by
    rw [hM1eq]
    exact add_nonneg hm1a hm1b
  have hP3 : P3 q G H = 4 * bX3 q G H := by simp [P3, hL]
  have hQ3 : Q3 q G H = 4 * Real.sqrt q * bX3 q G H := rfl
  have hR3 : R3 q G H = 4 * q * bX3 q G H := rfl
  have hm3 : 0 ≤ M3 := by
    simp only [M3]
    rw [hP3, hQ3, hR3, mode3_eq hqpos.le]
    exact mul_nonneg (by linarith) (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hnonneg : 0 ≤ Qlin q G H u w := by
    rw [hQ']
    linarith
  by_contra hnotpos
  have hzero : Qlin q G H u w = 0 := by linarith
  have hsum : M1 + M3 = 0 := by rw [← hQ']; exact hzero
  have hm1z : M1 = 0 := by linarith
  have hm3z : M3 = 0 := by linarith
  rw [hM1eq] at hm1z
  have h1a : P1 q G H * a1 ^ 2 + R1 q G H * d1 ^ 2
      - 2 * Q1 q G H * a1 * d1 = 0 := by linarith [hm1a, hm1b]
  have h1b : P1 q G H * b1 ^ 2 + R1 q G H * c1 ^ 2
      + 2 * Q1 q G H * b1 * c1 = 0 := by linarith [hm1a, hm1b]
  obtain ⟨ha1, hd1⟩ := (binary_form_eq_zero hP1 hD1).mp h1a
  obtain ⟨hb1, hc1⟩ := by
    have h := (binary_form_eq_zero (P := P1 q G H) (R := R1 q G H)
      (Q := -(Q1 q G H)) (a := b1) (b := c1) hP1 (by simpa [sq] using hD1)).mp
      (by simpa [sq] using h1b)
    exact h
  have h3zero : 4 * bX3 q G H * ((a3 - Real.sqrt q * d3) ^ 2
      + (b3 + Real.sqrt q * c3) ^ 2) = 0 := by
    have h := hm3z
    simp only [M3] at h
    rw [hP3, hQ3, hR3, mode3_eq hqpos.le] at h
    exact h
  have hsqsum : (a3 - Real.sqrt q * d3) ^ 2
      + (b3 + Real.sqrt q * c3) ^ 2 = 0 := by
    rcases mul_eq_zero.mp h3zero with h | h
    · have hpos : 0 < 4 * bX3 q G H := by linarith
      linarith
    · exact h
  have hsa : 0 ≤ (a3 - Real.sqrt q * d3) ^ 2 := sq_nonneg _
  have hsb : 0 ≤ (b3 + Real.sqrt q * c3) ^ 2 := sq_nonneg _
  have hsq1 : (a3 - Real.sqrt q * d3) ^ 2 = 0 := by linarith
  have hsq2 : (b3 + Real.sqrt q * c3) ^ 2 = 0 := by linarith
  have hrel1 : a3 = Real.sqrt q * d3 := by
    have := (sq_eq_zero_iff.mp hsq1); linarith
  have hrel2 : b3 = - Real.sqrt q * c3 := by
    have := (sq_eq_zero_iff.mp hsq2); linarith
  have hfreq : fc1 u = 0 ∧ fs1 u = 0 ∧ fc1 w = 0 ∧ fs1 w = 0 ∧
      fc3 u = Real.sqrt q * fs3 w ∧ fs3 u = - Real.sqrt q * fc3 w := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact ha1def.symm.trans ha1
    · exact hb1def.symm.trans hb1
    · exact hc1def.symm.trans hc1
    · exact hd1def.symm.trans hd1
    · exact ha3def.symm.trans (hrel1.trans
        (congrArg (fun x => Real.sqrt q * x) hd3def))
    · exact hb3def.symm.trans (hrel2.trans
        (congrArg (fun x => - Real.sqrt q * x) hc3def))
  exact hnonrot ((freq3_null_iff_rotational hqpos hq1 u w hu hw).mp hfreq)

/-- Positivity of `Qlin` for a non-rotational odd tangent velocity. -/
theorem Qlin_pos_of_blocks_antiprism {q : ℝ} (hqpos : 0 < q) (hq1 : q < 1)
    (G H : Fin 5 → ℝ) {v : Points 8}
    (hv : Tangent (antiprism q) v) (hodd : OddVelocity v)
    (hP1 : 0 < P1 q G H)
    (hD1 : 0 < P1 q G H * R1 q G H - (Q1 q G H) ^ 2)
    (hX3 : 0 < bX3 q G H) (hL : bL q G = 0)
    (hnonrot : ¬ Rotational (antiprism q) v) :
    0 < Qlin q G H (uCoeff q v) (wCoeff q v) := by
  have hu : ∀ j, uCoeff q v (sh4 j) = - uCoeff q v j :=
    fun j => (odd_coeff_anti hqpos.le hq1.le hv hodd j).1
  have hw : ∀ j, wCoeff q v (sh4 j) = - wCoeff q v j :=
    fun j => (odd_coeff_anti hqpos.le hq1.le hv hodd j).2
  have hnonrot' : ¬ ∃ c b : ℝ,
      mkVel q (uCoeff q v) (wCoeff q v) = c • vRotX q + b • vRotY q := by
    rintro ⟨c, b, hcb⟩
    apply hnonrot
    have hveq : v = mkVel q (uCoeff q v) (wCoeff q v) := eq_mkVel hqpos.le hq1.le hv
    rw [hveq, hcb]
    exact rotational_add_smul (vRotX_rotational q) (vRotY_rotational q) c b
  exact Qlin_pos_of_blocks hqpos hq1 G H hu hw hP1 hD1 hX3 hL hnonrot'

end Sphere.Proofs.M818Work.OddGeom
