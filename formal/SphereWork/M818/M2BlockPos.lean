import SphereWork.M818.OddAssembly
import SphereWork.M818.M1Final
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Proof of the numerical block inequalities from `M1Final`

This file sums the single-exponential series positivity results of
`M1Final` over a finite positive spectrum and deduces the three strict
block inequalities required by `OddAssembly.M818_of_block_ineq`.
-/

noncomputable section
open scoped RealInnerProductSpace BigOperators
open Filter
open Sphere Sphere.Tasks
open Sphere.Proofs.M818Work.OddGeom
open Sphere.Proofs.M818M1

namespace Sphere.Proofs.M818Work.OddGeom

/-! ## Derivative formulas for a finite exponential sum -/

lemma deriv_eq_sum_expPot {f : ℝ → ℝ} {k : ℕ}
    (w lam : Fin k → ℝ) (c : ℝ)
    (hrep : ∀ t : ℝ, t < 1 → f t = c + ∑ j : Fin k, w j * expPot (lam j) t)
    {t : ℝ} (ht : t < 1) :
    deriv f t = ∑ j : Fin k, w j * lam j * expPot (lam j) t :=
  (hasDerivAt_finiteSpectrum w lam c hrep ht).deriv

lemma iteratedDeriv_two_eq_sum_expPot {f : ℝ → ℝ} {k : ℕ}
    (w lam : Fin k → ℝ) (c : ℝ)
    (hrep : ∀ t : ℝ, t < 1 → f t = c + ∑ j : Fin k, w j * expPot (lam j) t)
    {t : ℝ} (ht : t < 1) :
    iteratedDeriv 2 f t = ∑ j : Fin k, w j * lam j ^ 2 * expPot (lam j) t := by
  have hderiv_fun : deriv f =ᶠ[nhds t]
      (fun x => ∑ j : Fin k, w j * lam j * expPot (lam j) x) := by
    filter_upwards [Iio_mem_nhds ht] with x hx
    exact (hasDerivAt_finiteSpectrum w lam c hrep hx).deriv
  have hsum : HasDerivAt (fun x => ∑ j : Fin k, w j * lam j * expPot (lam j) x)
      (∑ j : Fin k, w j * lam j ^ 2 * expPot (lam j) t) t := by
    refine HasDerivAt.fun_sum (fun j _ => ?_)
    have hlin : HasDerivAt (fun x : ℝ => lam j * x) (lam j) t := by
      simpa using (hasDerivAt_id t).const_mul (lam j)
    have h := (hlin.exp).const_mul (w j * lam j)
    convert h using 1
    · funext x; simp [expPot]
    · simp [expPot]; ring
  have h2 : iteratedDeriv 2 f = deriv (deriv f) := by
    rw [show (2 : ℕ) = 1 + 1 by norm_num, iteratedDeriv_succ, iteratedDeriv_one]
  rw [h2, hderiv_fun.deriv_eq]
  exact hsum.deriv

lemma tval_lt_one {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 3) :
    ∀ l : Fin 5, l ≠ 4 → Sphere.Proofs.M818M1.tval q l < 1 := by
  intro l hl
  have hrr : Sphere.Proofs.M818M1.rr < 1 := by
    have := (sqrt2_bounds).2
    simpa [Sphere.Proofs.M818M1.rr] using this
  have hrrpos : 0 < Sphere.Proofs.M818M1.rr := by
    have := (sqrt2_bounds).1
    simpa [Sphere.Proofs.M818M1.rr] using this
  fin_cases l
  · simp [Sphere.Proofs.M818M1.tval, Sphere.Proofs.M818M1.t1]; linarith
  · simp [Sphere.Proofs.M818M1.tval, Sphere.Proofs.M818M1.t2]; linarith
  · simp [Sphere.Proofs.M818M1.tval, Sphere.Proofs.M818M1.t3]
    nlinarith
  · simp [Sphere.Proofs.M818M1.tval, Sphere.Proofs.M818M1.t4]
    nlinarith
  · exact absurd rfl hl

lemma Gf_eq_sum_comp {f : ℝ → ℝ} {k : ℕ}
    (w lam : Fin k → ℝ) (c : ℝ)
    (hrep : ∀ t : ℝ, t < 1 → f t = c + ∑ j : Fin k, w j * expPot (lam j) t)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 3) (l : Fin 5) (hl : l ≠ 4) :
    Gf f q l = ∑ j : Fin k, w j * Gfun q (lam j) l := by
  have ht := tval_lt_one hq0 hq1 l hl
  rw [Gf, deriv_eq_sum_expPot w lam c hrep ht]
  fin_cases l
  · simp [Gfun, Sphere.Proofs.M818M1.tval, Sphere.Proofs.M818M1.t1, expPot, mul_assoc]
  · simp [Gfun, Sphere.Proofs.M818M1.tval, Sphere.Proofs.M818M1.t2, expPot, mul_assoc]
  · simp [Gfun, Sphere.Proofs.M818M1.tval, Sphere.Proofs.M818M1.t3, expPot, mul_assoc]
  · simp [Gfun, Sphere.Proofs.M818M1.tval, Sphere.Proofs.M818M1.t4, expPot, mul_assoc]
  · exact absurd rfl hl

lemma Hf_eq_sum_comp {f : ℝ → ℝ} {k : ℕ}
    (w lam : Fin k → ℝ) (c : ℝ)
    (hrep : ∀ t : ℝ, t < 1 → f t = c + ∑ j : Fin k, w j * expPot (lam j) t)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1 / 3) (l : Fin 5) (hl : l ≠ 4) :
    Hf f q l = ∑ j : Fin k, w j * Hfun q (lam j) l := by
  have ht := tval_lt_one hq0 hq1 l hl
  rw [Hf, iteratedDeriv_two_eq_sum_expPot w lam c hrep ht]
  fin_cases l
  · simp [Hfun, Sphere.Proofs.M818M1.tval, Sphere.Proofs.M818M1.t1, expPot, mul_assoc]
  · simp [Hfun, Sphere.Proofs.M818M1.tval, Sphere.Proofs.M818M1.t2, expPot, mul_assoc]
  · simp [Hfun, Sphere.Proofs.M818M1.tval, Sphere.Proofs.M818M1.t3, expPot, mul_assoc]
  · simp [Hfun, Sphere.Proofs.M818M1.tval, Sphere.Proofs.M818M1.t4, expPot, mul_assoc]
  · exact absurd rfl hl

/-! ## Linearity of the block entries under finite sums -/

lemma bL_sum {k : ℕ} (q : ℝ) (w : Fin k → ℝ) (G : Fin k → Fin 5 → ℝ) :
    bL q (fun l => ∑ j : Fin k, w j * G j l)
      = ∑ j : Fin k, w j * bL q (G j) := by
  simp only [bL, Finset.mul_sum]
  simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma bX_sum {k : ℕ} (q : ℝ) (w : Fin k → ℝ)
    (G H : Fin k → Fin 5 → ℝ) :
    bX q (fun l => ∑ j : Fin k, w j * G j l)
        (fun l => ∑ j : Fin k, w j * H j l)
      = ∑ j : Fin k, w j * bX q (G j) (H j) := by
  simp only [bX, Finset.mul_sum]
  simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  simp only [Finset.mul_sum]
  simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma bY_sum {k : ℕ} (q : ℝ) (w : Fin k → ℝ)
    (G H : Fin k → Fin 5 → ℝ) :
    bY q (fun l => ∑ j : Fin k, w j * G j l)
        (fun l => ∑ j : Fin k, w j * H j l)
      = ∑ j : Fin k, w j * bY q (G j) (H j) := by
  simp only [bY, Finset.mul_sum]
  simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  simp only [Finset.mul_sum]
  simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma bYq_sum {k : ℕ} (q : ℝ) (w : Fin k → ℝ)
    (G H : Fin k → Fin 5 → ℝ) :
    bYq q (fun l => ∑ j : Fin k, w j * G j l)
        (fun l => ∑ j : Fin k, w j * H j l)
      = ∑ j : Fin k, w j * bYq q (G j) (H j) := by
  simp only [bYq, Finset.mul_sum]
  simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  simp only [Finset.mul_sum]
  simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma bZ_sum {k : ℕ} (q : ℝ) (w : Fin k → ℝ)
    (G H : Fin k → Fin 5 → ℝ) :
    bZ q (fun l => ∑ j : Fin k, w j * G j l)
        (fun l => ∑ j : Fin k, w j * H j l)
      = ∑ j : Fin k, w j * bZ q (G j) (H j) := by
  simp only [bZ, Finset.mul_sum]
  simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  simp only [Finset.mul_sum]
  simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma bX3_sum {k : ℕ} (q : ℝ) (w : Fin k → ℝ)
    (G H : Fin k → Fin 5 → ℝ) :
    bX3 q (fun l => ∑ j : Fin k, w j * G j l)
        (fun l => ∑ j : Fin k, w j * H j l)
      = ∑ j : Fin k, w j * bX3 q (G j) (H j) := by
  simp only [bX3, Finset.mul_sum]
  simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  simp only [Finset.mul_sum]
  simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring


/-! ## Stationarity of the height from `FamilyMin` -/

lemma bL_Gf_eq (f : ℝ → ℝ) (q : ℝ) :
    bL q (Gf f q) =
      deriv f (c1 q) + deriv f (c2 q)
        - (1 + Real.sqrt 2 / 2) * deriv f (c3 q)
        - (1 - Real.sqrt 2 / 2) * deriv f (c4 q) := by
  have ht1 : Sphere.Proofs.M818M1.t1 q = c1 q := rfl
  have ht2 : Sphere.Proofs.M818M1.t2 q = c2 q := rfl
  have ht3 : Sphere.Proofs.M818M1.t3 q = c3 q := by
    simp [Sphere.Proofs.M818M1.t3, c3, Sphere.Proofs.M818M1.rr]; ring
  have ht4 : Sphere.Proofs.M818M1.t4 q = c4 q := by
    simp [Sphere.Proofs.M818M1.t4, c4, Sphere.Proofs.M818M1.rr]; ring
  have hrr : Sphere.Proofs.M818M1.rr = Real.sqrt 2 / 2 := rfl
  simp only [bL, Gf, Sphere.Proofs.M818M1.tval, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, Fin.isValue, ht1, ht2, ht3, ht4, hrr]

lemma bL_eq_zero_of_familyMin {f : ℝ → ℝ} {k : ℕ}
    (w lam : Fin k → ℝ) (c : ℝ)
    (hrep : ∀ t : ℝ, t < 1 → f t = c + ∑ j : Fin k, w j * expPot (lam j) t)
    {q : ℝ} (hfam : FamilyMin f q) (hq0 : 0 < q) (hqhi : q < 1 / 3) :
    bL q (Gf f q) = 0 := by
  have hq1 : q < 1 := by linarith
  have hloc : IsLocalMin (squareEnergy f) q := by
    filter_upwards [Ioo_mem_nhds hq0 hq1] with s hs
    rw [← antiprism_energy (le_of_lt hs.1) (le_of_lt hs.2),
      ← antiprism_energy (le_of_lt hq0) (le_of_lt hq1)]
    exact hfam.2 s hs
  have hderiv := squareEnergy_hasDerivAt w lam c hrep (le_of_lt hq0) hqhi
  have hzero := hloc.hasDerivAt_eq_zero hderiv
  have hL : deriv f (c1 q) + deriv f (c2 q)
      - (1 + Real.sqrt 2 / 2) * deriv f (c3 q)
      - (1 - Real.sqrt 2 / 2) * deriv f (c4 q) = 0 := by linarith
  rw [bL_Gf_eq]
  exact hL

/-! ## The block inequalities for a finite positive spectrum -/

theorem block_ineq_of_finiteSpectrum (f : ℝ → ℝ) (q : ℝ)
    (hfin : ∃ k, FiniteSpectrum f k) (hfam : FamilyMin f q)
    (hqlo : sqMin < q) (hqhi : q < (1 : ℝ) / 3) :
    0 < P1 q (Gf f q) (Hf f q) ∧
    0 < P1 q (Gf f q) (Hf f q) * R1 q (Gf f q) (Hf f q)
        - (Q1 q (Gf f q) (Hf f q)) ^ 2 ∧
    0 < bX3 q (Gf f q) (Hf f q) := by
  obtain ⟨k, hfin'⟩ := hfin
  obtain ⟨hkpos, w, lam, c, hpos, hrep⟩ := hfin'
  have hq0 : 0 < q := lt_trans sqMin_pos hqlo
  have hq13 : (13 : ℝ) / 50 < q := lt_trans sqMin_gt_13_50 hqlo
  have hqne : q ≠ 0 := hq0.ne'
  have hmdpos : 0 < md q := md_pos hq0 (by linarith)
  have hmd : md q ≠ 0 := hmdpos.ne'
  haveI : Nonempty (Fin k) := ⟨⟨0, hkpos⟩⟩
  -- component equalities
  have hG0 := Gf_eq_sum_comp w lam c hrep hq0 hqhi 0 (by decide)
  have hG1 := Gf_eq_sum_comp w lam c hrep hq0 hqhi 1 (by decide)
  have hG2 := Gf_eq_sum_comp w lam c hrep hq0 hqhi 2 (by decide)
  have hG3 := Gf_eq_sum_comp w lam c hrep hq0 hqhi 3 (by decide)
  have hH0 := Hf_eq_sum_comp w lam c hrep hq0 hqhi 0 (by decide)
  have hH1 := Hf_eq_sum_comp w lam c hrep hq0 hqhi 1 (by decide)
  have hH2 := Hf_eq_sum_comp w lam c hrep hq0 hqhi 2 (by decide)
  have hH3 := Hf_eq_sum_comp w lam c hrep hq0 hqhi 3 (by decide)
  have hbL : bL q (Gf f q) = ∑ j : Fin k, w j * bL q (Gfun q (lam j)) := by
    have heq : bL q (Gf f q)
        = bL q (fun l => ∑ j : Fin k, w j * Gfun q (lam j) l) := by
      simp only [bL, hG0, hG1, hG2, hG3]
    rw [heq, bL_sum]
  have hbX : bX q (Gf f q) (Hf f q)
      = ∑ j : Fin k, w j * bX q (Gfun q (lam j)) (Hfun q (lam j)) := by
    have heq : bX q (Gf f q) (Hf f q)
        = bX q (fun l => ∑ j : Fin k, w j * Gfun q (lam j) l)
            (fun l => ∑ j : Fin k, w j * Hfun q (lam j) l) := by
      simp only [bX, hG0, hG2, hG3, hH0, hH2, hH3]
    rw [heq, bX_sum]
  have hbY : bY q (Gf f q) (Hf f q)
      = ∑ j : Fin k, w j * bY q (Gfun q (lam j)) (Hfun q (lam j)) := by
    have heq : bY q (Gf f q) (Hf f q)
        = bY q (fun l => ∑ j : Fin k, w j * Gfun q (lam j) l)
            (fun l => ∑ j : Fin k, w j * Hfun q (lam j) l) := by
      simp only [bY, hG0, hG2, hG3, hH0, hH2, hH3]
    rw [heq, bY_sum]
  have hbZ : bZ q (Gf f q) (Hf f q)
      = ∑ j : Fin k, w j * bZ q (Gfun q (lam j)) (Hfun q (lam j)) := by
    have heq : bZ q (Gf f q) (Hf f q)
        = bZ q (fun l => ∑ j : Fin k, w j * Gfun q (lam j) l)
            (fun l => ∑ j : Fin k, w j * Hfun q (lam j) l) := by
      simp only [bZ, hG0, hG2, hG3, hH0, hH2, hH3]
    rw [heq, bZ_sum]
  have hbX3 : bX3 q (Gf f q) (Hf f q)
      = ∑ j : Fin k, w j * bX3 q (Gfun q (lam j)) (Hfun q (lam j)) := by
    have heq : bX3 q (Gf f q) (Hf f q)
        = bX3 q (fun l => ∑ j : Fin k, w j * Gfun q (lam j) l)
            (fun l => ∑ j : Fin k, w j * Hfun q (lam j) l) := by
      simp only [bX3, hG0, hG2, hG3, hH0, hH2, hH3]
    rw [heq, bX3_sum]
  -- stationarity
  have hL0 : bL q (Gf f q) = 0 :=
    bL_eq_zero_of_familyMin w lam c hrep hfam hq0 hqhi
  -- total entries
  have hZmod : bZ q (Gf f q) (Hf f q)
      = ∑ j : Fin k, w j * (bZ q (Gfun q (lam j)) (Hfun q (lam j))
          - 2 * bL q (Gfun q (lam j))) := by
    rw [hbZ]
    have h0 : (∑ j : Fin k, w j * bL q (Gfun q (lam j))) = 0 := by
      rw [← hbL]; exact hL0
    calc (∑ j : Fin k, w j * bZ q (Gfun q (lam j)) (Hfun q (lam j)))
        = ∑ j : Fin k, (w j * bZ q (Gfun q (lam j)) (Hfun q (lam j))
            - 2 * (w j * bL q (Gfun q (lam j)))) := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, h0]
          ring
      _ = ∑ j : Fin k, w j * (bZ q (Gfun q (lam j)) (Hfun q (lam j))
            - 2 * bL q (Gfun q (lam j))) := by
          exact Finset.sum_congr rfl fun j _ => by ring
  -- positivity of the quadratic form for every nonzero vector
  have hquad : ∀ x y : ℝ, x ≠ 0 ∨ y ≠ 0 →
      0 < x ^ 2 * bX q (Gf f q) (Hf f q)
        + 2 * x * y * bZ q (Gf f q) (Hf f q)
        + y ^ 2 * bY q (Gf f q) (Hf f q) := by
    intro x y hxy
    have heq : x ^ 2 * bX q (Gf f q) (Hf f q)
        + 2 * x * y * bZ q (Gf f q) (Hf f q)
        + y ^ 2 * bY q (Gf f q) (Hf f q)
        = ∑ j : Fin k, w j *
            (x ^ 2 * bX q (Gfun q (lam j)) (Hfun q (lam j))
              + 2 * x * y * (bZ q (Gfun q (lam j)) (Hfun q (lam j))
                - 2 * bL q (Gfun q (lam j)))
              + y ^ 2 * bY q (Gfun q (lam j)) (Hfun q (lam j))) := by
      rw [hbX, hbY, hZmod]
      simp only [Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [heq]
    refine Finset.sum_pos (fun j _ => ?_) Finset.univ_nonempty
    exact mul_pos (hpos j).1
      (quad_form_exp_pos q (lam j) hq13 hqlo hqhi (hpos j).2 x y hxy)
  have hXpos : 0 < bX q (Gf f q) (Hf f q) := by
    have h := hquad 1 0 (Or.inl one_ne_zero)
    simpa using h
  have hdet0 : 0 < bX q (Gf f q) (Hf f q) *
      (bX q (Gf f q) (Hf f q) * bY q (Gf f q) (Hf f q)
        - (bZ q (Gf f q) (Hf f q)) ^ 2) := by
    have hvec : (- bZ q (Gf f q) (Hf f q)) ≠ 0 ∨ bX q (Gf f q) (Hf f q) ≠ 0 :=
      Or.inr hXpos.ne'
    have h := hquad (- bZ q (Gf f q) (Hf f q)) (bX q (Gf f q) (Hf f q)) hvec
    have hval : (- bZ q (Gf f q) (Hf f q)) ^ 2 * bX q (Gf f q) (Hf f q)
        + 2 * (- bZ q (Gf f q) (Hf f q)) * bX q (Gf f q) (Hf f q)
            * bZ q (Gf f q) (Hf f q)
        + bX q (Gf f q) (Hf f q) ^ 2 * bY q (Gf f q) (Hf f q)
        = bX q (Gf f q) (Hf f q) *
          (bX q (Gf f q) (Hf f q) * bY q (Gf f q) (Hf f q)
            - (bZ q (Gf f q) (Hf f q)) ^ 2) := by ring
    rwa [hval] at h
  have hdet : 0 < bX q (Gf f q) (Hf f q) * bY q (Gf f q) (Hf f q)
      - (bZ q (Gf f q) (Hf f q)) ^ 2 :=
    pos_of_mul_pos_right hdet0 hXpos.le
  -- rewrite P1, R1, Q1 and conclude
  have hP1eq : P1 q (Gf f q) (Hf f q) = 4 * bX q (Gf f q) (Hf f q) := by
    simp only [P1, hL0]
    ring
  have hR1eq : R1 q (Gf f q) (Hf f q)
      = 4 * q * bY q (Gf f q) (Hf f q) := by
    simp only [R1]
    rw [bYq_eq q hqne (Gf f q) (Hf f q)]
    ring
  have hQ1eq : Q1 q (Gf f q) (Hf f q)
      = -4 * Real.sqrt q * bZ q (Gf f q) (Hf f q) := rfl
  have hqsq : Real.sqrt q ^ 2 = q := Real.sq_sqrt hq0.le
  have hD1eq : P1 q (Gf f q) (Hf f q) * R1 q (Gf f q) (Hf f q)
      - (Q1 q (Gf f q) (Hf f q)) ^ 2
      = 16 * q * (bX q (Gf f q) (Hf f q) * bY q (Gf f q) (Hf f q)
          - (bZ q (Gf f q) (Hf f q)) ^ 2) := by
    rw [hP1eq, hR1eq, hQ1eq]
    ring_nf
    try rw [hqsq]
    try ring
  refine ⟨?_, ?_, ?_⟩
  · rw [hP1eq]
    nlinarith [hXpos]
  · rw [hD1eq]
    exact mul_pos (mul_pos (by norm_num) hq0) hdet
  · rw [hbX3]
    exact Finset.sum_pos (fun j _ => mul_pos (hpos j).1
      (bX3_exp_pos q (lam j) hq13 hqlo hqhi (hpos j).2)) Finset.univ_nonempty

end Sphere.Proofs.M818Work.OddGeom

