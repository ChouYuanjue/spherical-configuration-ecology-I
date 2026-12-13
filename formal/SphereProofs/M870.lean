import SphereTasks.Part8C
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.EulerSineProd
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace Sphere.Proofs
open Sphere.Tasks

private theorem vLegendre_one : ∀ l : ℕ, vLegendre l 1 = 1 := by
  intro l
  induction l using Nat.twoStepInduction with
  | zero => simp [vLegendre]
  | one => simp [vLegendre]
  | more n hn hn1 =>
      rw [vLegendre]
      have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
      field_simp
      rw [hn, hn1]
      ring

private theorem laplace_numeric_bound (l : ℕ) (t : ℝ)
    (hl : 256 ≤ l) (ht : |t| ≤ 0.81) :
    Real.sqrt (Real.pi / (2 * (l : ℝ) * (1 - t ^ 2))) < 1 / 7 := by
  have htlo : -(81 / 100 : ℝ) ≤ t := by
    have := (abs_le.mp ht).1
    norm_num at this ⊢
    exact this
  have hthi : t ≤ 81 / 100 := by
    have := (abs_le.mp ht).2
    norm_num at this ⊢
    exact this
  have htsq : t ^ 2 ≤ (81 / 100 : ℝ) ^ 2 := by nlinarith [sq_nonneg (t - 81 / 100)]
  have hfactor : (3439 / 10000 : ℝ) ≤ 1 - t ^ 2 := by norm_num at htsq ⊢; linarith
  have hl' : (256 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
  have hprod : (256 : ℝ) * (3439 / 10000) ≤ (l : ℝ) * (1 - t ^ 2) :=
    mul_le_mul hl' hfactor (by norm_num) (by norm_num)
  have hden : 0 < 2 * (l : ℝ) * (1 - t ^ 2) := by positivity
  rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 1 / 7)]
  apply (div_lt_iff₀ hden).2
  have hpi : Real.pi < (315 : ℝ) / 100 := by
    have heq : (3.15 : ℝ) = 315 / 100 := by norm_num
    rw [← heq]
    exact Real.pi_lt_d2
  norm_num at hprod
  nlinarith

private noncomputable def laplaceZ (t s u : ℝ) : ℂ :=
  (t : ℂ) + Complex.I * (s : ℂ) * (Real.cos u : ℂ)

private noncomputable def laplaceMoment (t s : ℝ) (n : ℕ) : ℂ :=
  ∫ u in (0 : ℝ)..Real.pi, laplaceZ t s u ^ n

private theorem laplaceZ_hasDerivAt (t s u : ℝ) :
    HasDerivAt (laplaceZ t s) (-Complex.I * (s : ℂ) * (Real.sin u : ℂ)) u := by
  have hc : HasDerivAt (fun x : ℝ => (Real.cos x : ℂ)) (-(Real.sin u : ℂ)) u := by
    simpa using (Real.hasDerivAt_cos u).ofReal_comp
  convert (hc.const_mul (Complex.I * (s : ℂ))).add_const (t : ℂ) using 1
  · funext x
    simp [laplaceZ, Complex.ofReal_cos]
    ring
  · ring

private theorem laplaceMoment_ibp (t s : ℝ) (n : ℕ) :
    (∫ u in (0 : ℝ)..Real.pi,
      (Real.sin u : ℂ) * ((n : ℂ) * laplaceZ t s u ^ (n - 1) *
        (-Complex.I * (s : ℂ) * (Real.sin u : ℂ)))) =
      -∫ u in (0 : ℝ)..Real.pi,
        (Real.cos u : ℂ) * laplaceZ t s u ^ n := by
  have hu : ∀ u ∈ Set.uIcc (0 : ℝ) Real.pi,
      HasDerivAt (fun x : ℝ => (Real.sin x : ℂ)) (Real.cos u : ℂ) u := by
    intro u hu
    simpa using (Real.hasDerivAt_sin u).ofReal_comp
  have hv : ∀ u ∈ Set.uIcc (0 : ℝ) Real.pi,
      HasDerivAt (fun x : ℝ => laplaceZ t s x ^ n)
        ((n : ℂ) * laplaceZ t s u ^ (n - 1) *
          (-Complex.I * (s : ℂ) * (Real.sin u : ℂ))) u := by
    intro u hu
    exact (laplaceZ_hasDerivAt t s u).pow n
  have hzcont : Continuous (laplaceZ t s) := by
    change Continuous (fun u => (t : ℂ) + Complex.I * (s : ℂ) * (Real.cos u : ℂ))
    fun_prop
  have hu' : IntervalIntegrable (fun u : ℝ => (Real.cos u : ℂ)) MeasureTheory.volume 0 Real.pi := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hv' : IntervalIntegrable
      (fun u : ℝ => (n : ℂ) * laplaceZ t s u ^ (n - 1) *
        (-Complex.I * (s : ℂ) * (Real.sin u : ℂ))) MeasureTheory.volume 0 Real.pi := by
    apply Continuous.intervalIntegrable
    exact (continuous_const.mul (hzcont.pow _)).mul (by fun_prop)
  have h := intervalIntegral.integral_smul_deriv_eq_deriv_smul hu hv hu' hv'
  simpa [Real.sin_zero, Real.sin_pi, mul_assoc] using h

private theorem laplaceMoment_step (t s : ℝ) (hunit : t ^ 2 + s ^ 2 = 1)
    (n : ℕ) (hn : 1 ≤ n) :
    ((n + 1 : ℕ) : ℂ) * laplaceMoment t s (n + 1) =
      (2 * (n : ℂ) + 1) * (t : ℂ) * laplaceMoment t s n -
        (n : ℂ) * laplaceMoment t s (n - 1) := by
  let z := laplaceZ t s
  let C : ℂ := ∫ u in (0 : ℝ)..Real.pi, (Real.cos u : ℂ) * z u ^ n
  let D : ℂ := ∫ u in (0 : ℝ)..Real.pi, (Real.sin u : ℂ) ^ 2 * z u ^ (n - 1)
  have hnEq : n - 1 + 1 = n := Nat.sub_add_cancel hn
  have hunitC : (t : ℂ) ^ 2 + (s : ℂ) ^ 2 = 1 := by exact_mod_cast hunit
  have hzcont : Continuous (laplaceZ t s) := by
    change Continuous (fun u => (t : ℂ) + Complex.I * (s : ℂ) * (Real.cos u : ℂ))
    fun_prop
  have hzi (m : ℕ) : IntervalIntegrable (fun u : ℝ => laplaceZ t s u ^ m)
      MeasureTheory.volume 0 Real.pi := by
    apply Continuous.intervalIntegrable
    exact hzcont.pow m
  have hA : Complex.I * (s : ℂ) * C =
      laplaceMoment t s (n + 1) - (t : ℂ) * laplaceMoment t s n := by
    dsimp [C, z]
    rw [← intervalIntegral.integral_const_mul]
    calc
      _ = ∫ u in (0 : ℝ)..Real.pi,
          (laplaceZ t s u - (t : ℂ)) * laplaceZ t s u ^ n := by
            apply intervalIntegral.integral_congr
            intro u hu
            simp [laplaceZ]
            noncomm_ring
      _ = ∫ u in (0 : ℝ)..Real.pi,
          (laplaceZ t s u ^ (n + 1) - (t : ℂ) * laplaceZ t s u ^ n) := by
            apply intervalIntegral.integral_congr
            intro u hu
            simp only [pow_succ]
            ring
      _ = _ := by
            simp only [laplaceMoment]
            rw [intervalIntegral.integral_sub (hzi (n + 1))
              ((hzi n).const_mul (t : ℂ)), intervalIntegral.integral_const_mul]
  have hB : (s : ℂ) ^ 2 * D = laplaceMoment t s (n + 1) -
      2 * (t : ℂ) * laplaceMoment t s n + laplaceMoment t s (n - 1) := by
    dsimp [D, z]
    rw [← intervalIntegral.integral_const_mul]
    calc
      _ = ∫ u in (0 : ℝ)..Real.pi,
          (laplaceZ t s u ^ 2 - 2 * (t : ℂ) * laplaceZ t s u + 1) *
            laplaceZ t s u ^ (n - 1) := by
              apply intervalIntegral.integral_congr
              intro u hu
              have hz : laplaceZ t s u = (t : ℂ) + Complex.I * (s : ℂ) *
                  (Real.cos u : ℂ) := rfl
              change (s : ℂ) ^ 2 * ((Real.sin u : ℂ) ^ 2 * laplaceZ t s u ^ (n - 1)) = _
              have hsincos : (Real.sin u : ℂ) ^ 2 + (Real.cos u : ℂ) ^ 2 = 1 := by
                exact_mod_cast Real.sin_sq_add_cos_sq u
              have hsrel : (s : ℂ) ^ 2 * (Real.sin u : ℂ) ^ 2 =
                  (laplaceZ t s u ^ 2 - 2 * (t : ℂ) * laplaceZ t s u + 1) := by
                calc
                  _ = (s : ℂ) ^ 2 * (1 - (Real.cos u : ℂ) ^ 2) := by
                    rw [← hsincos]
                    ring
                  _ = 1 - (t : ℂ) ^ 2 - (s : ℂ) ^ 2 * (Real.cos u : ℂ) ^ 2 := by
                    calc
                      _ = (s : ℂ) ^ 2 - (s : ℂ) ^ 2 * (Real.cos u : ℂ) ^ 2 := by ring
                      _ = _ := by rw [← hunitC]; ring
                  _ = _ := by
                    rw [hz]
                    ring_nf
                    rw [Complex.I_sq]
                    ring
              calc
                _ = ((s : ℂ) ^ 2 * (Real.sin u : ℂ) ^ 2) * laplaceZ t s u ^ (n - 1) := by ring
                _ = _ := by rw [hsrel]
      _ = ∫ u in (0 : ℝ)..Real.pi,
          (laplaceZ t s u ^ (n + 1) - 2 * (t : ℂ) * laplaceZ t s u ^ n +
            laplaceZ t s u ^ (n - 1)) := by
              apply intervalIntegral.integral_congr
              intro u hu
              have hpow1 : laplaceZ t s u ^ n =
                  laplaceZ t s u ^ (n - 1) * laplaceZ t s u := by
                rw [← hnEq, pow_succ]
                have hidx : n - 1 + 1 - 1 = n - 1 := by omega
                rw [hidx]
              have hpow2 : laplaceZ t s u ^ (n + 1) =
                  laplaceZ t s u ^ (n - 1) * laplaceZ t s u ^ 2 := by
                have heq : n + 1 = (n - 1) + 2 := by omega
                rw [heq, pow_add, pow_succ]
              change (laplaceZ t s u ^ 2 - 2 * (t : ℂ) * laplaceZ t s u + 1) *
                laplaceZ t s u ^ (n - 1) =
                  laplaceZ t s u ^ (n + 1) - 2 * (t : ℂ) * laplaceZ t s u ^ n +
                    laplaceZ t s u ^ (n - 1)
              rw [hpow1, hpow2]
              ring
      _ = _ := by
            simp only [laplaceMoment]
            have hlin :
                (∫ u in (0 : ℝ)..Real.pi,
                    laplaceZ t s u ^ (n + 1) - 2 * (t : ℂ) * laplaceZ t s u ^ n +
                      laplaceZ t s u ^ (n - 1)) =
                  (∫ u in (0 : ℝ)..Real.pi, laplaceZ t s u ^ (n + 1)) -
                    2 * (t : ℂ) * (∫ u in (0 : ℝ)..Real.pi, laplaceZ t s u ^ n) +
                    (∫ u in (0 : ℝ)..Real.pi, laplaceZ t s u ^ (n - 1)) := by
              rw [intervalIntegral.integral_add (by
                exact (hzi (n + 1)).sub ((hzi n).const_mul (2 * (t : ℂ)))) (hzi (n - 1)),
                intervalIntegral.integral_sub (hzi (n + 1)) ((hzi n).const_mul (2 * (t : ℂ))),
                intervalIntegral.integral_const_mul]
            rw [hlin]
  have hC : C = Complex.I * (n : ℂ) * (s : ℂ) * D := by
    have h := laplaceMoment_ibp t s n
    have hleft :
        (∫ u in (0 : ℝ)..Real.pi,
          (Real.sin u : ℂ) * ((n : ℂ) * laplaceZ t s u ^ (n - 1) *
            (-Complex.I * (s : ℂ) * (Real.sin u : ℂ)))) =
          (-Complex.I * (n : ℂ) * (s : ℂ)) * D := by
      calc
        _ = ∫ u in (0 : ℝ)..Real.pi,
            (-Complex.I * (n : ℂ) * (s : ℂ)) *
              ((Real.sin u : ℂ) ^ 2 * laplaceZ t s u ^ (n - 1)) := by
                apply intervalIntegral.integral_congr
                intro u hu
                ring
        _ = _ := by rw [intervalIntegral.integral_const_mul]
    have h' : (-Complex.I * (n : ℂ) * (s : ℂ)) * D = -C := by
      simpa [C, D, mul_comm, mul_left_comm, mul_assoc] using hleft.symm.trans h
    calc
      C = -(-C) := by ring
      _ = -((-Complex.I * (n : ℂ) * (s : ℂ)) * D) := by rw [← h']
      _ = _ := by ring
  have hrel : laplaceMoment t s (n + 1) - (t : ℂ) * laplaceMoment t s n =
      -(n : ℂ) * (laplaceMoment t s (n + 1) - 2 * (t : ℂ) *
        laplaceMoment t s n + laplaceMoment t s (n - 1)) := by
    calc
      _ = Complex.I * (s : ℂ) * C := hA.symm
      _ = Complex.I * (s : ℂ) * (Complex.I * (n : ℂ) * (s : ℂ) * D) := by rw [hC]
      _ = -(n : ℂ) * ((s : ℂ) ^ 2 * D) := by
            have hI : Complex.I * Complex.I = -1 := by
              calc
                _ = Complex.I ^ 2 := by ring
                _ = -1 := Complex.I_sq
            calc
              _ = Complex.I * Complex.I * ((n : ℂ) * (s : ℂ) ^ 2 * D) := by ring
              _ = -1 * ((n : ℂ) * (s : ℂ) ^ 2 * D) := by rw [hI]
              _ = _ := by ring
      _ = _ := by rw [hB]
  push_cast
  linear_combination hrel

private theorem laplaceMoment_eq_legendre (t s : ℝ) (hunit : t ^ 2 + s ^ 2 = 1) :
    ∀ n : ℕ, laplaceMoment t s n = (Real.pi : ℂ) * (vLegendre n t : ℂ) := by
  have hcos : (∫ u in (0 : ℝ)..Real.pi, (Real.cos u : ℂ)) = 0 := by
    rw [intervalIntegral.integral_ofReal]
    simp [integral_cos]
  intro n
  induction n using Nat.twoStepInduction with
  | zero => simp [laplaceMoment, laplaceZ, vLegendre]
  | one =>
      have hcos' :
          (∫ u in (0 : ℝ)..Real.pi, Complex.I * (s : ℂ) * (Real.cos u : ℂ)) = 0 := by
        rw [intervalIntegral.integral_const_mul, hcos]
        simp
      have hconst : IntervalIntegrable (fun _ : ℝ => (t : ℂ))
          MeasureTheory.volume 0 Real.pi := by
        apply Continuous.intervalIntegrable
        fun_prop
      have hcosint : IntervalIntegrable (fun u : ℝ => (Real.cos u : ℂ))
          MeasureTheory.volume 0 Real.pi := by
        apply Continuous.intervalIntegrable
        fun_prop
      have hcosScaledInt : IntervalIntegrable
          (fun u : ℝ => Complex.I * (s : ℂ) * (Real.cos u : ℂ))
          MeasureTheory.volume 0 Real.pi := by
        apply Continuous.intervalIntegrable
        fun_prop
      simp only [laplaceMoment, laplaceZ, vLegendre, pow_one]
      rw [intervalIntegral.integral_add hconst hcosScaledInt, hcos',
        intervalIntegral.integral_const]
      simp
  | more n ih ih1 =>
      have hstep := laplaceMoment_step t s hunit (n + 1) (by omega)
      have hsub : n + 1 - 1 = n := by omega
      have hidx : n + 1 + 1 = n + 2 := by omega
      rw [hidx] at hstep
      push_cast at hstep
      rw [ih1, ih] at hstep
      have hdenNat : n + 2 ≠ 0 := by omega
      have hden : (↑(n + 2 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hdenNat
      have hden' : (2 + (n : ℂ)) ≠ 0 := by
        convert hden using 1
        push_cast
        ring
      have hden'' : ((n : ℂ) + 2) ≠ 0 := by
        convert hden using 1
        push_cast
        ring
      have hL : (2 + (n : ℂ)) * (vLegendre (n + 2) t : ℂ) =
          (2 * (n : ℂ) + 3) * (t : ℂ) * (vLegendre (n + 1) t : ℂ) -
            (n + 1 : ℂ) * (vLegendre n t : ℂ) := by
        rw [vLegendre]
        push_cast
        field_simp [hden'']
        ring
      have hstep' : (2 + (n : ℂ)) * laplaceMoment t s (n + 2) =
          (2 * (n : ℂ) + 3) * (t : ℂ) *
              ((Real.pi : ℂ) * (vLegendre (n + 1) t : ℂ)) -
            (n + 1 : ℂ) * ((Real.pi : ℂ) * (vLegendre n t : ℂ)) := by
        convert hstep using 1 <;> ring
      have hscaled : (2 + (n : ℂ)) * laplaceMoment t s (n + 2) =
          (2 + (n : ℂ)) * ((Real.pi : ℂ) * (vLegendre (n + 2) t : ℂ)) := by
        calc
          _ = (2 * (n : ℂ) + 3) * (t : ℂ) *
                ((Real.pi : ℂ) * (vLegendre (n + 1) t : ℂ)) -
              (n + 1 : ℂ) * ((Real.pi : ℂ) * (vLegendre n t : ℂ)) := hstep'
          _ = (Real.pi : ℂ) *
                ((2 * (n : ℂ) + 3) * (t : ℂ) * (vLegendre (n + 1) t : ℂ) -
                  (n + 1 : ℂ) * (vLegendre n t : ℂ)) := by ring
          _ = _ := by rw [← hL]; ring
      exact (mul_left_cancel₀ hden') hscaled

private theorem laplaceZ_norm_sq (t s u : ℝ) (hunit : t ^ 2 + s ^ 2 = 1) :
    ‖laplaceZ t s u‖ ^ 2 = 1 - s ^ 2 * (Real.sin u) ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [laplaceZ, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.cos_ofReal_re, Complex.cos_ofReal_im]
  have htrig := Real.sin_sq_add_cos_sq u
  nlinarith

private theorem one_sub_le_exp_neg (x : ℝ) : 1 - x ≤ Real.exp (-x) := by
  have h := Real.add_one_le_exp (-x)
  linarith

private theorem laplaceZ_pow_norm_le (t s u : ℝ) (hunit : t ^ 2 + s ^ 2 = 1)
    (n : ℕ) :
    ‖laplaceZ t s u ^ n‖ ≤
      Real.exp (-((n : ℝ) * s ^ 2 * (Real.sin u) ^ 2) / 2) := by
  have hx : 0 ≤ s ^ 2 * (Real.sin u) ^ 2 := by positivity
  have hsq := laplaceZ_norm_sq t s u hunit
  have hbaseSq : ‖laplaceZ t s u‖ ^ 2 ≤ Real.exp (-(s ^ 2 * (Real.sin u) ^ 2)) := by
    rw [hsq]
    exact one_sub_le_exp_neg _
  have hbase : ‖laplaceZ t s u‖ ≤ Real.exp (-(s ^ 2 * (Real.sin u) ^ 2) / 2) := by
    have hexp : (Real.exp (-(s ^ 2 * (Real.sin u) ^ 2) / 2)) ^ 2 =
        Real.exp (-(s ^ 2 * (Real.sin u) ^ 2)) := by
      rw [pow_two, ← Real.exp_add]
      congr 1
      ring
    have hle : ‖laplaceZ t s u‖ ^ 2 ≤
        (Real.exp (-(s ^ 2 * (Real.sin u) ^ 2) / 2)) ^ 2 := by
      rw [hexp]
      exact hbaseSq
    have hn := norm_nonneg (laplaceZ t s u)
    have he := Real.exp_pos (-(s ^ 2 * (Real.sin u) ^ 2) / 2)
    nlinarith [hle, sq_nonneg (‖laplaceZ t s u‖ -
      Real.exp (-(s ^ 2 * (Real.sin u) ^ 2) / 2))]
  calc
    _ = ‖laplaceZ t s u‖ ^ n := by rw [norm_pow]
    _ ≤ Real.exp (-(s ^ 2 * (Real.sin u) ^ 2) / 2) ^ n := by
      exact pow_le_pow_left₀ (norm_nonneg _) hbase n
    _ = _ := by
      rw [← Real.exp_nat_mul]
      congr 1
      ring

private theorem gaussian_interval_le (b c : ℝ) (hb : 0 < b) (hc : 0 ≤ c) :
    (∫ x in (0 : ℝ)..c, Real.exp (-b * x ^ 2)) ≤ Real.sqrt (Real.pi / b) / 2 := by
  have hf : MeasureTheory.IntegrableOn (fun x : ℝ => Real.exp (-b * x ^ 2)) (Set.Ioi 0) :=
    (integrableOn_Ioi_exp_neg_mul_sq_iff).2 hb
  have hsplit := intervalIntegral.integral_Ioi_sub_Ioi hf hc
  have htail : 0 ≤ ∫ x in Set.Ioi c, Real.exp (-b * x ^ 2) := by
    apply MeasureTheory.integral_nonneg
    intro x
    exact (Real.exp_pos _).le
  rw [integral_gaussian_Ioi] at hsplit
  linarith

private theorem gaussian_sine_interval_le (a : ℝ) (ha : 0 < a) :
    (∫ u in (0 : ℝ)..(Real.pi / 2), Real.exp (-a * (Real.sin u) ^ 2)) ≤
      Real.sqrt (Real.pi / (a * (2 / Real.pi) ^ 2)) / 2 := by
  let b := a * (2 / Real.pi) ^ 2
  have hb : 0 < b := by dsimp [b]; positivity
  have hmono : ∀ u ∈ Set.Icc (0 : ℝ) (Real.pi / 2),
      Real.exp (-a * (Real.sin u) ^ 2) ≤ Real.exp (-b * u ^ 2) := by
    intro u hu
    have hs := Real.mul_le_sin hu.1 (by simpa using hu.2)
    have hratio : 0 ≤ 2 / Real.pi := div_nonneg (by norm_num) Real.pi_pos.le
    have hl : 0 ≤ 2 / Real.pi * u := mul_nonneg hratio hu.1
    have hsq : (2 / Real.pi * u) ^ 2 ≤ (Real.sin u) ^ 2 := by
      nlinarith [sq_nonneg (Real.sin u - (2 / Real.pi * u))]
    have hexp : -a * (Real.sin u) ^ 2 ≤ -b * u ^ 2 := by
      dsimp [b]
      nlinarith [sq_nonneg u, (Real.pi_pos : 0 < Real.pi), mul_nonneg (sq_nonneg u) (sq_nonneg (2 / Real.pi))]
    exact Real.exp_le_exp.mpr hexp
  have hcont1 : IntervalIntegrable (fun u : ℝ => Real.exp (-a * (Real.sin u) ^ 2))
      MeasureTheory.volume 0 (Real.pi / 2) := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hcont2 : IntervalIntegrable (fun u : ℝ => Real.exp (-b * u ^ 2))
      MeasureTheory.volume 0 (Real.pi / 2) := by
    apply Continuous.intervalIntegrable
    fun_prop
  have h := intervalIntegral.integral_mono_on (by positivity : (0 : ℝ) ≤ Real.pi / 2)
    hcont1 hcont2 hmono
  have hg := gaussian_interval_le b (Real.pi / 2) hb (by positivity)
  dsimp [b] at h ⊢
  exact h.trans hg

private theorem gaussian_sine_full_le (a : ℝ) (ha : 0 < a) :
    (∫ u in (0 : ℝ)..Real.pi, Real.exp (-a * (Real.sin u) ^ 2)) ≤
      Real.sqrt (Real.pi / (a * (2 / Real.pi) ^ 2)) := by
  let f : ℝ → ℝ := fun u => Real.exp (-a * (Real.sin u) ^ 2)
  have hf : IntervalIntegrable f MeasureTheory.volume 0 Real.pi := by
    apply Continuous.intervalIntegrable
    dsimp [f]
    fun_prop
  have hleft : IntervalIntegrable f MeasureTheory.volume 0 (Real.pi / 2) := by
    apply Continuous.intervalIntegrable
    dsimp [f]
    fun_prop
  have hright : IntervalIntegrable f MeasureTheory.volume (Real.pi / 2) Real.pi := by
    apply Continuous.intervalIntegrable
    dsimp [f]
    fun_prop
  have hadd := intervalIntegral.integral_add_adjacent_intervals hleft hright
  have hsymm : (∫ u in (Real.pi / 2)..Real.pi, f u) =
      ∫ u in (0 : ℝ)..(Real.pi / 2), f u := by
    calc
      _ = ∫ u in (Real.pi / 2)..Real.pi, f (Real.pi - u) := by
        apply intervalIntegral.integral_congr
        intro u hu
        dsimp [f]
        rw [Real.sin_pi_sub]
      _ = ∫ u in (Real.pi - Real.pi)..(Real.pi - Real.pi / 2), f u := by
        rw [intervalIntegral.integral_comp_sub_left]
      _ = _ := by congr 1 <;> ring
  rw [← hadd, hsymm]
  have hhalf := gaussian_sine_interval_le a ha
  dsimp [f] at hhalf ⊢
  linarith

private theorem laplace_legendre_bound (l : ℕ) (t : ℝ)
    (hl : 256 ≤ l) (ht : |t| ≤ 0.81) :
    |vLegendre l t| ≤ Real.sqrt (Real.pi / (2 * (l : ℝ) * (1 - t ^ 2))) := by
  have htlo : -(81 / 100 : ℝ) ≤ t := by
    have h := (abs_le.mp ht).1
    norm_num at h ⊢
    exact h
  have hthi : t ≤ 81 / 100 := by
    have h := (abs_le.mp ht).2
    norm_num at h ⊢
    exact h
  have htSq : t ^ 2 ≤ (81 / 100 : ℝ) ^ 2 := by
    nlinarith [sq_nonneg (t - 81 / 100), sq_nonneg (t + 81 / 100)]
  have hpos : 0 < 1 - t ^ 2 := by nlinarith
  let s := Real.sqrt (1 - t ^ 2)
  have hsSq : s ^ 2 = 1 - t ^ 2 := by
    dsimp [s]
    exact Real.sq_sqrt (le_of_lt hpos)
  have hunit : t ^ 2 + s ^ 2 = 1 := by dsimp [s]; rw [Real.sq_sqrt (le_of_lt hpos)]; ring
  have hspos : 0 < s := by dsimp [s]; positivity
  have ha : 0 < ((l : ℝ) * s ^ 2 / 2) := by
    have hl' : (0 : ℝ) < (l : ℝ) := by exact_mod_cast (by omega : 0 < l)
    positivity
  let a := (l : ℝ) * s ^ 2 / 2
  have hnorm : ‖laplaceMoment t s l‖ ≤
      ∫ u in (0 : ℝ)..Real.pi, Real.exp (-a * (Real.sin u) ^ 2) := by
    have hcomplex : IntervalIntegrable (fun u : ℝ => laplaceZ t s u ^ l)
        MeasureTheory.volume 0 Real.pi := by
      apply Continuous.intervalIntegrable
      have hz : Continuous (laplaceZ t s) := by
        change Continuous (fun u => (t : ℂ) + Complex.I * (s : ℂ) * (Real.cos u : ℂ))
        fun_prop
      exact hz.pow l
    have hreal : IntervalIntegrable (fun u : ℝ => Real.exp (-a * (Real.sin u) ^ 2))
        MeasureTheory.volume 0 Real.pi := by
      apply Continuous.intervalIntegrable
      fun_prop
    have hpoint : ∀ u ∈ Set.Icc (0 : ℝ) Real.pi,
        ‖laplaceZ t s u ^ l‖ ≤ Real.exp (-a * (Real.sin u) ^ 2) := by
      intro u hu
      have h := laplaceZ_pow_norm_le t s u hunit l
      have heq : -((l : ℝ) * s ^ 2 * (Real.sin u) ^ 2) / 2 =
          -a * (Real.sin u) ^ 2 := by dsimp [a]; ring
      rw [heq] at h
      exact h
    have hnormInt : IntervalIntegrable (fun u : ℝ => ‖laplaceZ t s u ^ l‖)
        MeasureTheory.volume 0 Real.pi := hcomplex.norm
    have hmono := intervalIntegral.integral_mono_on (by positivity : (0 : ℝ) ≤ Real.pi)
      hnormInt hreal hpoint
    have hintegral := intervalIntegral.norm_integral_le_integral_norm
      (f := fun u : ℝ => laplaceZ t s u ^ l) (μ := MeasureTheory.volume)
      (by positivity : (0 : ℝ) ≤ Real.pi)
    exact hintegral.trans hmono
  have hgauss := gaussian_sine_full_le a ha
  have hleg := laplaceMoment_eq_legendre t s hunit l
  have hnormeq : ‖laplaceMoment t s l‖ = Real.pi * |vLegendre l t| := by
    rw [hleg, norm_mul, Complex.norm_real, Complex.norm_real]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  have hscaled : Real.pi * |vLegendre l t| ≤
      Real.sqrt (Real.pi / (a * (2 / Real.pi) ^ 2)) := by
    calc
      _ = ‖laplaceMoment t s l‖ := hnormeq.symm
      _ ≤ _ := hnorm.trans hgauss
  have hconst : Real.sqrt (Real.pi / (a * (2 / Real.pi) ^ 2)) / Real.pi =
      Real.sqrt (Real.pi / (2 * (l : ℝ) * (1 - t ^ 2))) := by
    have hleft : 0 ≤ Real.sqrt (Real.pi / (a * (2 / Real.pi) ^ 2)) / Real.pi := by positivity
    have hright : 0 ≤ Real.sqrt (Real.pi / (2 * (l : ℝ) * (1 - t ^ 2))) := by positivity
    have hsquares : (Real.sqrt (Real.pi / (a * (2 / Real.pi) ^ 2)) / Real.pi) ^ 2 =
        (Real.sqrt (Real.pi / (2 * (l : ℝ) * (1 - t ^ 2)))) ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      dsimp [a]
      field_simp
      rw [hsSq]
    nlinarith [hleft, hright]
  calc
    |vLegendre l t| ≤ Real.sqrt (Real.pi / (a * (2 / Real.pi) ^ 2)) / Real.pi :=
      (le_div_iff₀ Real.pi_pos).2 (by simpa [mul_comm] using hscaled)
    _ = Real.sqrt (Real.pi / (2 * (l : ℝ) * (1 - t ^ 2))) := hconst

private theorem pairLegSum_nonneg_of_tail_bound (hM868 : M868)
    (hbound : ∀ (l : ℕ) (t : ℝ), 256 ≤ l → |t| ≤ 0.81 → |vLegendre l t| < 1 / 7)
    (hM869 : M869) : ∀ l : ℕ, 0 ≤ pairLegSum l := by
  intro l
  rcases hM869 with ⟨h0, h1, h2, h3, hfinite⟩
  by_cases hlarge : 256 ≤ l
  · have hrow : ∀ i : Fin 8, 0 ≤ ∑ j : Fin 8, vLegendre l (pairTable i j) := by
      intro i
      have hdiag : pairTable i i = 1 := (hM868.1 i i).2.1 (by rfl)
      have hrest : -(1 : ℝ) ≤ ∑ j ∈ Finset.univ \ {i}, vLegendre l (pairTable i j) := by
        calc
          -(1 : ℝ) = ∑ j ∈ Finset.univ \ {i}, (-(1 / 7 : ℝ)) := by
            simp [Finset.sum_const, Finset.card_sdiff, Finset.card_singleton]
          _ ≤ ∑ j ∈ Finset.univ \ {i}, vLegendre l (pairTable i j) := by
            apply Finset.sum_le_sum
            intro j hj
            have hjne : j ≠ i := by
              intro hji
              subst j
              exact (Finset.mem_sdiff.mp hj).2 (Finset.mem_singleton_self i)
            have hne : i ≠ j := Ne.symm hjne
            have habs := (hM868.1 i j).2.2 hne |>.1
            have h := hbound l (pairTable i j) hlarge habs
            exact (abs_lt.mp h).1.le
      have hsplit :
          (∑ j : Fin 8, vLegendre l (pairTable i j)) =
            vLegendre l (pairTable i i) +
              ∑ j ∈ Finset.univ \ {i}, vLegendre l (pairTable i j) := by
        simp
      rw [hsplit, hdiag, vLegendre_one]
      linarith
    unfold pairLegSum
    exact Finset.sum_nonneg fun i hi => hrow i
  · by_cases h3le : 3 ≤ l
    · exact le_trans (by norm_num : (0 : ℝ) ≤ 15667 / 10000) (hfinite l h3le (by omega))
    · interval_cases l
      · rw [h0]; norm_num
      · rw [h1]
      · rw [h2]

theorem verifiedM870 (hM868 : M868) (hM869 : M869) : M870 := by
  refine ⟨?_, ?_⟩
  · intro l t hl ht
    exact (laplace_legendre_bound l t hl ht).trans_lt
      (laplace_numeric_bound l t hl ht)
  · exact pairLegSum_nonneg_of_tail_bound hM868
      (fun l t hl ht => (laplace_legendre_bound l t hl ht).trans_lt
        (laplace_numeric_bound l t hl ht)) hM869

end Sphere.Proofs
