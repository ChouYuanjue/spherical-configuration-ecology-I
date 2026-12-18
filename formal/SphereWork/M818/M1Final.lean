import SphereWork.M818.M1Pos
import SphereWork.M818.OddSecondVar
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

noncomputable section
open scoped RealInnerProductSpace BigOperators
open Sphere Sphere.Tasks
open Sphere.Proofs.M818M2
open Sphere.Proofs.M818M2Pos
open Sphere.Proofs.M818M2Cert

namespace Sphere.Proofs.M818M1

lemma hasSum_pos_of_nonneg {a : ℕ → ℝ} {S : ℝ} (h : HasSum a S)
    (hnn : ∀ n : ℕ, 0 ≤ a n) (n0 : ℕ) (hpos : 0 < a n0) : 0 < S := by
  rw [← h.tsum_eq]
  exact h.summable.tsum_pos hnn n0 hpos

lemma ccoef_pos (q lam : ℝ) (hq0 : 0 < q) (hq1 : q < 1 / 3) (hlam : 0 < lam)
    (n : ℕ) : 0 < ccoef q lam n := by
  have hmd : 0 < md q := md_pos hq0 (by linarith)
  unfold ccoef
  have hfac : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hbase : 0 < lam * md q := mul_pos hlam hmd
  exact div_pos (mul_pos (mul_pos hlam (Real.exp_pos _)) (pow_pos hbase n)) hfac

lemma hasSum_mX (q lam : ℝ) (hΔ : md q ≠ 0) :
    HasSum (fun n : ℕ => ccoef q lam n * mX n q)
      (bX q (Gfun q lam) (Hfun q lam)) := by
  have h := hasSum_seqX q lam hΔ
  convert h using 1
  · ext n
    rw [seqX_eq q hΔ n]

lemma hasSum_mY (q lam : ℝ) (hq : q ≠ 0) (hΔ : md q ≠ 0) :
    HasSum (fun n : ℕ => ccoef q lam n * mY n q)
      (bY q (Gfun q lam) (Hfun q lam)) := by
  have h := hasSum_seqY q lam hΔ
  convert h using 1
  · ext n
    rw [seqY_eq q hq hΔ n]

lemma hasSum_mZmod (q lam : ℝ) (hq : q ≠ 0) (hΔ : md q ≠ 0) :
    HasSum (fun n : ℕ => ccoef q lam n * mZ n q)
      (bZ q (Gfun q lam) (Hfun q lam) - 2 * bL q (Gfun q lam)) := by
  have hZ := hasSum_seqZ q lam hΔ
  have hL := hasSum_seqL q lam hΔ
  have hsub := hZ.sub (hL.mul_left 2)
  convert hsub using 1
  · ext n
    rw [seqZ_eq q hΔ n]
    ring

lemma hasSum_mX3 (q lam : ℝ) (hΔ : md q ≠ 0) :
    HasSum (fun n : ℕ => ccoef q lam n * mX3 n q)
      (bX3 q (Gfun q lam) (Hfun q lam)) := by
  have h := hasSum_seqX3 q lam hΔ
  convert h using 1
  · ext n
    rw [seqX3_eq q hΔ n]

lemma mX_pos_all (q : ℝ) (hq13 : (13 : ℝ) / 50 < q) (hsq : sqMin < q)
    (hqlt : q < 1 / 3) (n : ℕ) : 0 < mX n q := by
  rcases n with _ | n
  · simp [mX]
  · by_cases h9 : n + 1 ≤ 9
    · exact mX_pos_small q ⟨hq13, hqlt⟩ (n + 1) (by omega) h9
    · have h10 : 10 ≤ n + 1 := by omega
      exact (mX_det_large q (le_of_lt hq13) hsq (le_of_lt hqlt) (n + 1) h10).1

lemma det_pos_all (q : ℝ) (hq13 : (13 : ℝ) / 50 < q) (hsq : sqMin < q)
    (hqlt : q < 1 / 3) (n : ℕ) (hn : 1 ≤ n) :
    0 < mX n q * mY n q - (mZ n q) ^ 2 := by
  by_cases h9 : n ≤ 9
  · exact det_pos_small q ⟨hq13, hqlt⟩ n hn h9
  · have h10 : 10 ≤ n := by omega
    exact (mX_det_large q (le_of_lt hq13) hsq (le_of_lt hqlt) n h10).2

lemma mX3_pos_all (q : ℝ) (hsq : sqMin < q) (hqlt : q < 1 / 3)
    (n : ℕ) (hn : 1 ≤ n) : 0 < mX3 n q := by
  have hq13 : (13 : ℝ) / 50 ≤ q := by linarith [sqMin_gt_13_50, hsq]
  exact mX3_pos q hq13 hsq (le_of_lt hqlt) n hn

lemma mono_quad_nonneg (q : ℝ) (hq13 : (13 : ℝ) / 50 < q) (hsq : sqMin < q)
    (hqlt : q < 1 / 3) (n : ℕ) (x y : ℝ) :
    0 ≤ mX n q * x ^ 2 + 2 * mZ n q * x * y + mY n q * y ^ 2 := by
  rcases n with _ | n
  · simp only [mX, mY, mZ]
    have hsq' : 0 ≤ (x - y) ^ 2 := sq_nonneg (x - y)
    nlinarith [hsq']
  · have hX := mX_pos_all q hq13 hsq hqlt (n + 1)
    have hdet := det_pos_all q hq13 hsq hqlt (n + 1) (by omega)
    have hXne : mX (n + 1) q ≠ 0 := hX.ne'
    have hform : mX (n + 1) q * x ^ 2 + 2 * mZ (n + 1) q * x * y +
        mY (n + 1) q * y ^ 2 =
        ((mX (n + 1) q * x + mZ (n + 1) q * y) ^ 2 +
          (mX (n + 1) q * mY (n + 1) q - (mZ (n + 1) q) ^ 2) * y ^ 2) /
          mX (n + 1) q := by
      field_simp [hXne]
      ring
    rw [hform]
    exact div_nonneg (add_nonneg (sq_nonneg _) (mul_nonneg hdet.le (sq_nonneg y))) hX.le

lemma mono_quad_pos (q : ℝ) (hq13 : (13 : ℝ) / 50 < q) (hsq : sqMin < q)
    (hqlt : q < 1 / 3) (n : ℕ) (hn : 1 ≤ n) (x y : ℝ) (hxy : x ≠ 0 ∨ y ≠ 0) :
    0 < mX n q * x ^ 2 + 2 * mZ n q * x * y + mY n q * y ^ 2 := by
  have hX := mX_pos_all q hq13 hsq hqlt n
  have hdet := det_pos_all q hq13 hsq hqlt n hn
  have hXne : mX n q ≠ 0 := hX.ne'
  have hform : mX n q * x ^ 2 + 2 * mZ n q * x * y + mY n q * y ^ 2 =
      ((mX n q * x + mZ n q * y) ^ 2 +
        (mX n q * mY n q - (mZ n q) ^ 2) * y ^ 2) / mX n q := by
    field_simp [hXne]
    ring
  rw [hform]
  apply div_pos _ hX
  by_cases hy : y = 0
  · subst hy
    have hx : x ≠ 0 := by
      rcases hxy with h | h
      · exact h
      · exact absurd rfl h
    have hsq : 0 < (mX n q * x) ^ 2 := by
      apply sq_pos_of_ne_zero
      exact mul_ne_zero hXne hx
    simpa using hsq
  · have h1 : 0 < (mX n q * mY n q - (mZ n q) ^ 2) * y ^ 2 :=
      mul_pos hdet (sq_pos_of_ne_zero hy)
    nlinarith [sq_nonneg (mX n q * x + mZ n q * y)]

lemma quad_form_exp_pos (q lam : ℝ) (hq13 : (13 : ℝ) / 50 < q) (hsq : sqMin < q)
    (hqlt : q < 1 / 3) (hlam : 0 < lam) (x y : ℝ) (hxy : x ≠ 0 ∨ y ≠ 0) :
    0 < x ^ 2 * bX q (Gfun q lam) (Hfun q lam) +
      2 * x * y * (bZ q (Gfun q lam) (Hfun q lam) - 2 * bL q (Gfun q lam)) +
      y ^ 2 * bY q (Gfun q lam) (Hfun q lam) := by
  have hqpos : 0 < q := by linarith
  have hqne : q ≠ 0 := hqpos.ne'
  have hmdpos : 0 < md q := md_pos hqpos (by linarith)
  have hmd : md q ≠ 0 := hmdpos.ne'
  have hX := hasSum_mX q lam hmd
  have hY := hasSum_mY q lam hqne hmd
  have hZ := hasSum_mZmod q lam hqne hmd
  have h1 := hX.mul_left (x ^ 2)
  have h2 := hZ.mul_left (2 * x * y)
  have h3 := hY.mul_left (y ^ 2)
  have hs := (h1.add h2).add h3
  have hS : HasSum (fun n : ℕ => ccoef q lam n *
      (mX n q * x ^ 2 + 2 * mZ n q * x * y + mY n q * y ^ 2))
      (x ^ 2 * bX q (Gfun q lam) (Hfun q lam) +
       2 * x * y * (bZ q (Gfun q lam) (Hfun q lam) - 2 * bL q (Gfun q lam)) +
       y ^ 2 * bY q (Gfun q lam) (Hfun q lam)) := by
    convert hs using 1
    · ext n; ring
  refine hasSum_pos_of_nonneg hS ?_ 1 ?_
  · intro n
    have hc := le_of_lt (ccoef_pos q lam hqpos hqlt hlam n)
    by_cases hn : n = 0
    · subst hn
      simp only [Nat.cast_zero, mX, mY, mZ]
      have hsq' : 0 ≤ (x - y) ^ 2 := sq_nonneg (x - y)
      have hform : (4 : ℝ) * x ^ 2 + 2 * (-4) * x * y + 4 * y ^ 2 = 4 * (x - y) ^ 2 := by
        ring
      rw [hform]
      exact mul_nonneg hc (by positivity)
    · have hn1 : 1 ≤ n := by omega
      exact mul_nonneg hc (mono_quad_nonneg q hq13 hsq hqlt n x y)
  · have hqpos2 : 0 < q := by linarith
    exact mul_pos (ccoef_pos q lam hqpos2 hqlt hlam 1)
      (mono_quad_pos q hq13 hsq hqlt 1 (by omega) x y hxy)

lemma bX3_exp_pos (q lam : ℝ) (hq13 : (13 : ℝ) / 50 < q) (hsq : sqMin < q)
    (hqlt : q < 1 / 3) (hlam : 0 < lam) :
    0 < bX3 q (Gfun q lam) (Hfun q lam) := by
  have hqpos : 0 < q := by linarith
  have hmdpos : 0 < md q := md_pos hqpos (by linarith)
  have hmd : md q ≠ 0 := hmdpos.ne'
  have h := hasSum_mX3 q lam hmd
  refine hasSum_pos_of_nonneg h ?_ 1 ?_
  · intro n
    rcases n with _ | n
    · simp [mX3]
    · exact mul_nonneg (le_of_lt (ccoef_pos q lam hqpos hqlt hlam (n + 1)))
        (le_of_lt (mX3_pos_all q hsq hqlt (n + 1) (by omega)))
  · exact mul_pos (ccoef_pos q lam hqpos hqlt hlam 1)
      (mX3_pos_all q hsq hqlt 1 (by omega))

end Sphere.Proofs.M818M1
