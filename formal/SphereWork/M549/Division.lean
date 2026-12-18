import SphereTasks.Part5
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

noncomputable section
namespace Sphere.Proofs.M549Work
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace Topology ContDiff

/-! Smooth division in one variable, with auxiliary parameters.
The identities hold globally, using the derivative value of the divided
difference at zero. Smoothness will only be used at the limiting parameters. -/

section
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {F : P → ℝ → ℝ} {p : P} {x : ℝ}

lemma partial_smooth (hf : ContDiffAt ℝ ∞ (Function.uncurry F) (p,x)) :
    ContDiffAt ℝ ∞ (fun y : P × ℝ => deriv (F y.1) y.2) (p,x) := by
  let H := fun y : P × ℝ => F y.1
  have h : ContDiffAt ℝ ∞ (Function.uncurry H) ((p,x),x) :=
    hf.comp (f := fun z : (P × ℝ) × ℝ => (z.1.1,z.2)) ((p,x),x)
      ((contDiffAt_fst.comp _ contDiffAt_fst).prodMk contDiffAt_snd)
  have a : ContDiffAt ℝ ∞ (fun y => fderiv ℝ (H y) y.2) (p,x) :=
    h.fderiv (g := Prod.snd) contDiffAt_snd (by simp)
  exact a.clm_apply (contDiffAt_const (c := (1:ℝ)))

lemma slope_smooth (hf : ContDiffAt ℝ ∞ (Function.uncurry F) (p,0)) :
    ContDiffAt ℝ ∞ (fun y : P × ℝ => dslope (F y.1) 0 y.2) (p,0) := by
  let H := fun y : P × ℝ => deriv (F y.1) y.2
  let G := fun y : P × ℝ => fun t : ℝ => H (y.1,t*y.2)
  have hh : ContDiffAt ℝ ∞ H (p,0) := partial_smooth hf
  apply contDiffAt_infty.mpr
  intro n
  have hn : (↑n : WithTop ℕ∞) ≠ ∞ := by exact_mod_cast (ENat.natCast_lt_top n).ne
  obtain ⟨r,hr,near⟩ := Metric.eventually_nhds_iff.mp
    (((contDiffAt_infty.mp hh n).eventually hn).and
      ((hf.of_le (m := 1) (by simp)).eventually (by simp)))
  let U := Metric.ball (p,(0:ℝ)) r
  have small (y : P × ℝ) (hy : y ∈ U) (t : ℝ) (ht : t ∈ uIcc (0:ℝ) 1) :
      dist (y.1,t*y.2) (p,(0:ℝ)) < r := by
    rw [uIcc_of_le zero_le_one] at ht
    change dist y (p,(0:ℝ)) < r at hy
    simp only [Prod.dist_eq,max_lt_iff,dist_zero_right,Real.norm_eq_abs] at hy ⊢
    rw [abs_mul,abs_of_nonneg ht.1]
    exact ⟨hy.1,(mul_le_of_le_one_left (abs_nonneg _) ht.2).trans_lt hy.2⟩
  have gc : ContDiffOn ℝ (n : ℕ∞) (Function.uncurry G) (U ×ˢ uIcc (0:ℝ) 1) := by
    rintro ⟨y,t⟩ ⟨hy,ht⟩
    exact ((near (small y hy t ht)).1.comp
      (f := fun z : (P × ℝ) × ℝ => (z.1.1,z.2*z.1.2)) (y,t)
      (by fun_prop)).contDiffWithinAt
  have hu : U ∈ 𝓝 (p,0) := Metric.ball_mem_nhds _ hr
  have int : ContDiffAt ℝ (n : ℕ∞) (fun y => ∫ t in (0:ℝ)..1, G y t) (p,0) :=
    (gc.parametric_intervalIntegral Metric.isOpen_ball).contDiffAt hu
  refine int.congr_of_eventuallyEq ?_
  filter_upwards [hu] with y hy
  by_cases e : y.2 = 0
  · simp [G,H,e]
  apply mul_left_cancel₀ e
  rw [← intervalIntegral.integral_const_mul]
  have d (t) (ht : t ∈ uIcc (0:ℝ) 1) :
      HasDerivAt (fun t : ℝ => F y.1 (t*y.2)) (y.2 * G y t) t := by
    have c : ContDiffAt ℝ 1 (F y.1) (t*y.2) :=
      (near (small y hy t ht)).2.comp (f := fun a => (y.1,a)) _ (by fun_prop)
    refine ((c.differentiableAt one_ne_zero).hasDerivAt.comp t
      ((hasDerivAt_id' t).mul_const y.2)).congr_deriv ?_
    simp [G,H,mul_comm]
  have g : ContinuousOn (fun t => y.2 * G y t) (uIcc (0:ℝ) 1) := by
    intro t ht
    exact (continuousAt_const.mul ((near (small y hy t ht)).1.continuousAt.comp
      (f := fun a => (y.1,a*y.2)) (by fun_prop))).continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt d g.intervalIntegrable,one_mul,zero_mul]
  simpa using sub_smul_dslope (F y.1) 0 y.2

end

def secondSlope (f : ℝ → ℝ) := dslope (dslope f 0) 0

lemma secondSlope_smooth {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {F : P → ℝ → ℝ} {p : P} (hf : ContDiffAt ℝ ∞ (Function.uncurry F) (p,0)) :
    ContDiffAt ℝ ∞ (fun y : P × ℝ => secondSlope (F y.1) y.2) (p,0) :=
  slope_smooth (F := fun p => dslope (F p) 0) (slope_smooth hf)

lemma slope_identity (f : ℝ → ℝ) (x : ℝ) : x * dslope f 0 x = f x - f 0 := by
  simpa using sub_smul_dslope f 0 x

lemma slope2_identity (f : ℝ → ℝ) (x : ℝ) :
    f x = f 0 + x * deriv f 0 + x^2 * secondSlope f x := by
  have e := slope_identity (dslope f 0) x
  rw [dslope_same] at e
  unfold secondSlope
  linear_combination -slope_identity f x - x * e

lemma even_deriv_zero {f : ℝ → ℝ} (he : ∀ x, f (-x) = f x) : deriv f 0 = 0 := by
  have e := deriv_comp_neg f (0 : ℝ)
  rw [funext he,neg_zero] at e
  linarith

lemma even_second {f : ℝ → ℝ} (he : ∀ x, f (-x) = f x) (x : ℝ) :
    f x = f 0 + x^2 * secondSlope f x := by
  simpa only [even_deriv_zero he,mul_zero,add_zero] using slope2_identity f x

lemma second_even {f : ℝ → ℝ} (he : ∀ x, f (-x) = f x) (x : ℝ) :
    secondSlope f (-x) = secondSlope f x := by
  by_cases h : x = 0
  · simp [h]
  apply mul_left_cancel₀ (pow_ne_zero 2 h)
  have a := even_second he (-x)
  rw [he,neg_sq] at a
  exact add_left_cancel (a.symm.trans (even_second he x))

lemma two_coeff {g : ℝ → ℝ} {a b : ℝ} (hg : ContDiffAt ℝ 2 g 0) :
    iteratedDeriv 2 (fun x => a + b*x + x^2 * g x) 0 / 2 = g 0 := by
  rw [iteratedDeriv_fun_add (by fun_prop) (by fun_prop),
    iteratedDeriv_fun_mul (by fun_prop) hg]
  rw [iteratedDeriv_const_add (by norm_num),iteratedDeriv_const_mul _ (by fun_prop)]
  norm_num [Finset.sum_range_succ,iteratedDeriv_pow,Nat.descFactorial,
    iteratedDeriv_succ,iteratedDeriv_zero,deriv_id'']

lemma four_coeff {g : ℝ → ℝ} {a b : ℝ} (hg : ContDiffAt ℝ 4 g 0) :
    iteratedDeriv 4 (fun x => a + b*x^2 + x^4 * g x) 0 / 24 = g 0 := by
  rw [iteratedDeriv_fun_add (by fun_prop) (by fun_prop),
    iteratedDeriv_fun_mul (by fun_prop) hg]
  rw [iteratedDeriv_const_add (by norm_num),iteratedDeriv_const_mul _ (by fun_prop)]
  norm_num [Finset.sum_range_succ,iteratedDeriv_pow,Nat.descFactorial,Nat.choose]

end Sphere.Proofs.M549Work
