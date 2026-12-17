import SphereTasks.Part6
import SphereTasks.Part1B
import SphereFinite
import SphereAudit
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Topology.Sequences
import Mathlib.Analysis.Calculus.LocalExtr.Basic

noncomputable section
open scoped RealInnerProductSpace BigOperators Topology
open Filter Set MeasureTheory
set_option maxHeartbeats 250000
namespace Sphere.Proofs.M616Aux
open Sphere.Tasks

-- The great-circle variation calculations are adapted from M125/M126.
namespace M616Curves
variable {n : ℕ}
private def q (X v : Points n) (i : Fin n) (s : ℝ) : E :=
  (-(‖v i‖) * Real.sin (s * ‖v i‖)) • X i + Real.cos (s * ‖v i‖) • v i

private def rvec (X v : Points n) (i : Fin n) (s : ℝ) : E :=
  (-(‖v i‖ ^ 2) * Real.cos (s * ‖v i‖)) • X i +
    (-(‖v i‖) * Real.sin (s * ‖v i‖)) • v i

lemma hasDerivAt_lin (s r : ℝ) :
    HasDerivAt (fun t : ℝ => t * r) r s := by
  simpa using (hasDerivAt_id s).mul_const r

lemma hasDerivAt_sin_mul (s r : ℝ) :
    HasDerivAt (fun t : ℝ => Real.sin (t * r)) (Real.cos (s * r) * r) s := by
  simpa [Function.comp_def] using
    (Real.hasDerivAt_sin (s * r)).comp s (hasDerivAt_lin s r)

lemma hasDerivAt_cos_mul (s r : ℝ) :
    HasDerivAt (fun t : ℝ => Real.cos (t * r)) (-(Real.sin (s * r) * r)) s := by
  simpa [Function.comp_def] using
    (Real.hasDerivAt_cos (s * r)).comp s (hasDerivAt_lin s r)

lemma hasDerivAt_sphericalPath_apply (X v : Points n) (i : Fin n) (s : ℝ) :
    HasDerivAt (fun t : ℝ => sphericalPath X v t i) (q X v i s) s := by
  by_cases hv : v i = 0
  · have hconst : (fun t : ℝ => sphericalPath X v t i) = fun _ => X i := by
      funext t
      simp [sphericalPath, hv]
    have hq : q X v i s = 0 := by simp [q, hv]
    rw [hconst, hq]
    exact hasDerivAt_const s (X i)
  · have hr : ‖v i‖ ≠ 0 := norm_ne_zero_iff.mpr hv
    have hcos := hasDerivAt_cos_mul s ‖v i‖
    have hsin := hasDerivAt_sin_mul s ‖v i‖
    have hsin_div : HasDerivAt (fun t : ℝ => Real.sin (t * ‖v i‖) / ‖v i‖)
        (Real.cos (s * ‖v i‖)) s := by
      have h := hsin.div_const (‖v i‖)
      convert h using 1
      field_simp [hr]
    have hsum := (hcos.smul_const (X i)).add (hsin_div.smul_const (v i))
    have hfun : (fun t : ℝ => sphericalPath X v t i) =
        fun t : ℝ => Real.cos (t * ‖v i‖) • X i +
          (Real.sin (t * ‖v i‖) / ‖v i‖) • v i := by
      rfl
    rw [hfun]
    convert hsum using 1
    simp only [q]
    congr 1
    · congr 1
      ring

lemma hasDerivAt_q (X v : Points n) (i : Fin n) (s : ℝ) :
    HasDerivAt (q X v i) (rvec X v i s) s := by
  let r := ‖v i‖
  have hsin := hasDerivAt_sin_mul s r
  have hcos := hasDerivAt_cos_mul s r
  have hsc1 : HasDerivAt (fun t : ℝ => -r * Real.sin (t * r))
      ((-r) * (Real.cos (s * r) * r)) s := by
    simpa using hsin.const_mul (-r)
  have hsc2 : HasDerivAt (fun t : ℝ => Real.cos (t * r))
      (-(Real.sin (s * r) * r)) s := hcos
  have hsum := (hsc1.smul_const (X i)).add (hsc2.smul_const (v i))
  have hfun : q X v i = fun t : ℝ => (-r * Real.sin (t * r)) • X i +
      Real.cos (t * r) • v i := by
    rfl
  rw [hfun]
  convert hsum using 1
  simp only [rvec, r]
  congr 1
  · congr 1
    ring
  · congr 1
    ring

lemma p_zero (X v : Points n) (i : Fin n) :
    sphericalPath X v 0 i = X i := by
  simp [sphericalPath]

lemma q_zero (X v : Points n) (i : Fin n) :
    q X v i 0 = v i := by
  simp [q]

lemma rvec_zero (X v : Points n) (i : Fin n) :
    rvec X v i 0 = (-(‖v i‖ ^ 2)) • X i := by
  simp [rvec]




lemma sphericalPath_norm (X v : Points n) (hX : Configuration X) (hv : Tangent X v)
    (i : Fin n) (s : ℝ) : ‖sphericalPath X v s i‖ = 1 := by
  by_cases hw : v i = 0
  · simp [sphericalPath, hw, hX.2 i]
  · have hr : ‖v i‖ ≠ 0 := norm_ne_zero_iff.mpr hw
    let r := ‖v i‖
    let a := Real.cos (s * r)
    let b := Real.sin (s * r) / r
    have hperp : ⟪a • X i, b • v i⟫ = 0 := by
      rw [real_inner_smul_left, real_inner_smul_right, hv i]
      simp
    have h1 : ‖a • X i‖ ^ 2 = a ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, hX.2 i, mul_one, sq_abs]
    have h2 : ‖b • v i‖ ^ 2 = Real.sin (s * r) ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      have hb : b ^ 2 * r ^ 2 = Real.sin (s * r) ^ 2 := by
        dsimp [b]
        rw [div_pow]
        field_simp [hr]
        exact mul_div_cancel_left₀ _ (by simpa [r] using hr)
      simpa [r, sq] using hb
    have hnorm2 : ‖sphericalPath X v s i‖ ^ 2 = 1 := by
      have hpath : sphericalPath X v s i = a • X i + b • v i := rfl
      rw [hpath, norm_add_sq_real, hperp, h1, h2]
      simp only [mul_zero, add_zero]
      dsimp [a]
      nlinarith [Real.sin_sq_add_cos_sq (s * r)]
    nlinarith [norm_nonneg (sphericalPath X v s i)]


private def g (X v : Points n) (i j : Fin n) (s : ℝ) : ℝ :=
  ⟪sphericalPath X v s i, sphericalPath X v s j⟫

private def g' (X v : Points n) (i j : Fin n) (s : ℝ) : ℝ :=
  ⟪sphericalPath X v s i, q X v j s⟫ + ⟪q X v i s, sphericalPath X v s j⟫

lemma hasDerivAt_g (X v : Points n) (i j : Fin n) (s : ℝ) :
    HasDerivAt (g X v i j) (g' X v i j s) s := by
  have h := HasDerivAt.inner ℝ (hasDerivAt_sphericalPath_apply X v i s)
    (hasDerivAt_sphericalPath_apply X v j s)
  change HasDerivAt (fun t : ℝ => ⟪sphericalPath X v t i, sphericalPath X v t j⟫)
    (⟪sphericalPath X v s i, q X v j s⟫ + ⟪q X v i s, sphericalPath X v s j⟫) s
  convert h using 1

lemma g_zero (X v : Points n) (i j : Fin n) :
    g X v i j 0 = ⟪X i, X j⟫ := by
  simp [g, p_zero]

lemma g'_zero (X v : Points n) (i j : Fin n) :
    g' X v i j 0 = edgeD X v i j := by
  simp [g', edgeD, p_zero, q_zero, add_comm]

lemma hasDerivAt_g'_zero (X v : Points n) (i j : Fin n) :
    HasDerivAt (g' X v i j)
      (2 * ⟪v i, v j⟫ - ⟪X i, X j⟫ * (‖v i‖ ^ 2 + ‖v j‖ ^ 2)) 0 := by
  have hp_i := hasDerivAt_sphericalPath_apply X v i 0
  have hp_j := hasDerivAt_sphericalPath_apply X v j 0
  have hq_i := hasDerivAt_q X v i 0
  have hq_j := hasDerivAt_q X v j 0
  have h1 : HasDerivAt (fun s => ⟪sphericalPath X v s i, q X v j s⟫)
      (⟪sphericalPath X v 0 i, rvec X v j 0⟫ + ⟪q X v i 0, q X v j 0⟫) 0 :=
    HasDerivAt.inner ℝ hp_i hq_j
  have h2 : HasDerivAt (fun s => ⟪q X v i s, sphericalPath X v s j⟫)
      (⟪q X v i 0, q X v j 0⟫ + ⟪rvec X v i 0, sphericalPath X v 0 j⟫) 0 :=
    HasDerivAt.inner ℝ hq_i hp_j
  have h := h1.add h2
  convert h using 1
  · rfl
  · simp only [p_zero, q_zero, rvec_zero]
    rw [real_inner_smul_right, real_inner_smul_left]
    ring

lemma hasDerivAt_deriv_g (X v : Points n) (i j : Fin n) :
    HasDerivAt (deriv (g X v i j))
      (2 * ⟪v i, v j⟫ - ⟪X i, X j⟫ * (‖v i‖ ^ 2 + ‖v j‖ ^ 2)) 0 := by
  have heq : deriv (g X v i j) = g' X v i j := by
    funext s
    exact (hasDerivAt_g X v i j s).deriv
  rw [heq]
  exact hasDerivAt_g'_zero X v i j

lemma inner_lt_one_of_config (X : Points n) (hX : Configuration X)
    {i j : Fin n} (hij : i < j) : ⟪X i, X j⟫ < 1 := by
  have hne : X i - X j ≠ 0 := by
    intro h
    have heq : X i = X j := sub_eq_zero.mp h
    exact (ne_of_lt hij) (hX.1 heq)
  have hpos : 0 < ‖X i - X j‖ ^ 2 := by
    exact sq_pos_of_pos (norm_pos_iff.mpr hne)
  have hsq := norm_sub_sq_real (X i) (X j)
  rw [hX.2 i, hX.2 j] at hsq
  nlinarith

lemma eventually_g_lt_one (X v : Points n) (hX : Configuration X)
    {i j : Fin n} (hij : i < j) : ∀ᶠ s in 𝓝 (0 : ℝ), g X v i j s < 1 := by
  have hcont : ContinuousAt (g X v i j) 0 := (hasDerivAt_g X v i j 0).continuousAt
  have hlt : g X v i j 0 < 1 := by
    simpa [g_zero] using inner_lt_one_of_config X hX hij
  exact hcont.eventually_lt continuousAt_const hlt


lemma deriv_of_contDiffOn_two {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Set.Iio 1)) {x : ℝ} (hx : x < 1) :
    HasDerivAt f (deriv f x) x := by
  have hcat : ContDiffAt ℝ 2 f x := hf.contDiffAt (isOpen_Iio.mem_nhds hx)
  exact (hcat.differentiableAt (by norm_num)).hasDerivAt

lemma deriv_deriv_of_contDiffOn_two {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Set.Iio 1)) {x : ℝ} (hx : x < 1) :
    HasDerivAt (deriv f) ((iteratedDeriv 2 f) x) x := by
  have hcat : ContDiffAt ℝ 2 f x := hf.contDiffAt (isOpen_Iio.mem_nhds hx)
  have hcd1 : ContDiffAt ℝ 1 (deriv f) x := hcat.derivWithin (m := 1) (by norm_num)
  have hdiff : DifferentiableAt ℝ (deriv f) x := hcd1.differentiableAt (by norm_num)
  have h := hdiff.hasDerivAt
  have htwo : iteratedDeriv 2 f = deriv (deriv f) := by
    rw [show (2 : ℕ) = 1 + 1 by norm_num, iteratedDeriv_succ, iteratedDeriv_one]
  simpa [htwo] using h

lemma hasDerivAt_edgeF {f : ℝ → ℝ} {X v : Points n}
    (hf : ContDiffOn ℝ 2 f (Set.Iio 1)) (hX : Configuration X)
    {i j : Fin n} (hij : i < j) :
    HasDerivAt (fun s => f (g X v i j s))
      (deriv f ⟪X i, X j⟫ * edgeD X v i j) 0 := by
  have hlt := inner_lt_one_of_config X hX hij
  have hfd := deriv_of_contDiffOn_two hf hlt
  have hfd' : HasDerivAt f (deriv f ⟪X i, X j⟫) (g X v i j 0) := by
    simpa [g_zero] using hfd
  have hg0 := hasDerivAt_g X v i j 0
  have hcomp := hfd'.comp 0 hg0
  simpa [Function.comp_def, g'_zero] using hcomp

lemma hasDerivAt_edgeH {f : ℝ → ℝ} {X v : Points n}
    (hf : ContDiffOn ℝ 2 f (Set.Iio 1)) (hX : Configuration X)
    {i j : Fin n} (hij : i < j) :
    HasDerivAt (fun s => deriv f (g X v i j s) * g' X v i j s)
      (iteratedDeriv 2 f ⟪X i, X j⟫ * (edgeD X v i j) ^ 2 +
       deriv f ⟪X i, X j⟫ *
        (2 * ⟪v i, v j⟫ - ⟪X i, X j⟫ * (‖v i‖ ^ 2 + ‖v j‖ ^ 2))) 0 := by
  have hlt := inner_lt_one_of_config X hX hij
  have hfd := deriv_deriv_of_contDiffOn_two hf hlt
  have hfd' : HasDerivAt (deriv f) ((iteratedDeriv 2 f) ⟪X i, X j⟫)
      (g X v i j 0) := by
    simpa [g_zero] using hfd
  have hg0 := hasDerivAt_g X v i j 0
  have hcomp : HasDerivAt (fun s => deriv f (g X v i j s))
      ((iteratedDeriv 2 f ⟪X i, X j⟫) * edgeD X v i j) 0 := by
    have h := hfd'.comp 0 hg0
    simpa [Function.comp_def, g'_zero] using h
  have hprod := hcomp.mul (hasDerivAt_g'_zero X v i j)
  convert hprod using 1
  simp [g'_zero, g_zero]
  ring

lemma eventually_deriv_edge {f : ℝ → ℝ} {X v : Points n}
    (hf : ContDiffOn ℝ 2 f (Set.Iio 1)) (hX : Configuration X)
    {i j : Fin n} (hij : i < j) :
    deriv (fun s => f (g X v i j s)) =ᶠ[𝓝 (0 : ℝ)]
      fun s => deriv f (g X v i j s) * g' X v i j s := by
  filter_upwards [eventually_g_lt_one X v hX hij] with s hs
  have hcat : ContDiffAt ℝ 2 f (g X v i j s) :=
    hf.contDiffAt (isOpen_Iio.mem_nhds hs)
  have hdiff : DifferentiableAt ℝ f (g X v i j s) :=
    hcat.differentiableAt (by norm_num)
  have hcomp := hdiff.hasDerivAt.comp s (hasDerivAt_g X v i j s)
  simpa [Function.comp_def] using hcomp.deriv


lemma injective_of_inner_lt_one {Y : Points n}
    (hYnorm : ∀ i, ‖Y i‖ = 1)
    (hlt : ∀ i j : Fin n, i < j → ⟪Y i, Y j⟫ < 1) : Function.Injective Y := by
  intro i j hij
  by_contra hne
  have hne' : i ≠ j := hne
  rcases lt_or_gt_of_ne hne' with hltij | hgtij
  · have h := hlt i j hltij
    have hi : ⟪Y i, Y j⟫ = 1 := by
      rw [hij, real_inner_self_eq_norm_sq, hYnorm j]
      norm_num
    linarith
  · have h := hlt j i hgtij
    have hj : ⟪Y j, Y i⟫ = 1 := by
      rw [← hij, real_inner_self_eq_norm_sq, hYnorm i]
      norm_num
    linarith

lemma eventually_all_g_lt_one (X v : Points n) (hX : Configuration X) :
    ∀ᶠ s in 𝓝 (0 : ℝ), ∀ i j : Fin n, i < j → g X v i j s < 1 := by
  rw [Filter.eventually_all]
  intro i
  rw [Filter.eventually_all]
  intro j
  by_cases hij : i < j
  · filter_upwards [eventually_g_lt_one X v hX hij] with s hs
    intro _
    exact hs
  · exact Filter.Eventually.of_forall (fun s h => absurd h hij)

lemma eventually_configuration (X v : Points n) (hX : Configuration X)
    (hv : Tangent X v) :
    ∀ᶠ s in 𝓝 (0 : ℝ), Configuration (sphericalPath X v s) := by
  filter_upwards [eventually_all_g_lt_one X v hX] with s hs
  refine ⟨?_, fun i => sphericalPath_norm X v hX hv i s⟩
  exact injective_of_inner_lt_one
    (fun i => sphericalPath_norm X v hX hv i s) hs


lemma hasDerivAt_energy {f : ℝ → ℝ} {X v : Points n}
    (hf : ContDiffOn ℝ 2 f (Set.Iio 1)) (hX : Configuration X) :
    HasDerivAt (fun s => Energy (dot f) (sphericalPath X v s)) (firstVar f X v) 0 := by
  have hsum : HasDerivAt
      (fun s => ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => i < j),
        f (g X v i j s))
      (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => i < j),
        deriv f ⟪X i, X j⟫ * edgeD X v i j) 0 := by
    apply HasDerivAt.fun_sum
    intro i _
    apply HasDerivAt.fun_sum
    intro j hj
    exact hasDerivAt_edgeF hf hX (Finset.mem_filter.mp hj).2
  simpa [Energy, dot, firstVar, g] using hsum

lemma hasDerivAt_deriv_energy {f : ℝ → ℝ} {X v : Points n}
    (hf : ContDiffOn ℝ 2 f (Set.Iio 1)) (hX : Configuration X) :
    HasDerivAt (deriv (fun s => Energy (dot f) (sphericalPath X v s)))
      (secondVar f X v) 0 := by
  have heq : deriv (fun s => Energy (dot f) (sphericalPath X v s)) =ᶠ[𝓝 (0 : ℝ)]
      fun s => ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => i < j),
        deriv f (g X v i j s) * g' X v i j s := by
    filter_upwards [eventually_all_g_lt_one X v hX] with s hs
    have hderiv : HasDerivAt
        (fun s => ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => i < j),
          f (g X v i j s))
        (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => i < j),
          deriv f (g X v i j s) * g' X v i j s) s := by
      apply HasDerivAt.fun_sum
      intro i _
      apply HasDerivAt.fun_sum
      intro j hj
      have hlt := hs i j (Finset.mem_filter.mp hj).2
      have hcat : ContDiffAt ℝ 2 f (g X v i j s) :=
        hf.contDiffAt (isOpen_Iio.mem_nhds hlt)
      have hdiff : DifferentiableAt ℝ f (g X v i j s) :=
        hcat.differentiableAt (by norm_num)
      have hcomp := hdiff.hasDerivAt.comp s (hasDerivAt_g X v i j s)
      simpa [Function.comp_def] using hcomp
    have hfun : (fun s => Energy (dot f) (sphericalPath X v s)) =
        fun s => ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => i < j),
          f (g X v i j s) := by
      funext t
      simp [Energy, dot, g]
    rw [hfun]
    exact hderiv.deriv
  have hsum : HasDerivAt
      (fun s => ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => i < j),
        deriv f (g X v i j s) * g' X v i j s)
      (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => i < j),
        (iteratedDeriv 2 f ⟪X i, X j⟫ * (edgeD X v i j) ^ 2 +
         deriv f ⟪X i, X j⟫ *
          (2 * ⟪v i, v j⟫ - ⟪X i, X j⟫ * (‖v i‖ ^ 2 + ‖v j‖ ^ 2)))) 0 := by
    apply HasDerivAt.fun_sum
    intro i _
    apply HasDerivAt.fun_sum
    intro j hj
    exact hasDerivAt_edgeH hf hX (Finset.mem_filter.mp hj).2
  have hres := hsum.congr_of_eventuallyEq heq
  simpa [secondVar] using hres

end M616Curves
private lemma localMin_deriv_eq_zero {e : ℝ → ℝ} {a : ℝ}
    (hmin : IsLocalMin e 0) (hd : HasDerivAt e a 0) : a = 0 :=
  IsLocalMin.hasDerivAt_eq_zero hmin hd

/-- Second-order condition at an interior local minimum: `e''(0) ≥ 0`. -/
private lemma localMin_second_deriv_nonneg {e : ℝ → ℝ} {a b : ℝ}
    (hmin : IsLocalMin e 0) (hd : HasDerivAt e a 0)
    (hdd : HasDerivAt (deriv e) b 0) : 0 ≤ b := by
  by_contra hb
  push Not at hb
  have ha0 : deriv e 0 = 0 := by
    rw [hd.deriv]; exact IsLocalMin.hasDerivAt_eq_zero hmin hd
  -- the slope of `deriv e` at `0` tends to `b < 0`
  have hslope : Tendsto (fun t : ℝ => t⁻¹ * (deriv e (0 + t) - deriv e 0))
      (𝓝[>] (0:ℝ)) (𝓝 b) := by
    simpa [smul_eq_mul] using hdd.tendsto_slope_zero_right
  have hlt : ∀ᶠ t in 𝓝[>] (0:ℝ), t⁻¹ * (deriv e (0 + t) - deriv e 0) < b/2 :=
    hslope.eventually_lt tendsto_const_nhds (by linarith)
  have hneg : ∀ᶠ t in 𝓝[>] (0:ℝ), deriv e t < 0 := by
    filter_upwards [hlt, self_mem_nhdsWithin] with t ht htpos
    have ht0 : (0:ℝ) < t := htpos
    rw [zero_add, ha0, sub_zero] at ht
    have h1 : t * (t⁻¹ * deriv e t) < t * (b/2) := mul_lt_mul_of_pos_left ht ht0
    rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt ht0), one_mul] at h1
    nlinarith
  rw [eventually_nhdsWithin_iff] at hneg
  obtain ⟨ε, hεpos, hε⟩ := Metric.eventually_nhds_iff.mp hneg
  obtain ⟨ε₂, hε₂pos, hε₂⟩ := Metric.eventually_nhds_iff.mp hmin
  set D : ℝ := min ε ε₂ / 2 with hD
  have hDpos : 0 < D := by
    rw [hD]; positivity
  have hDlt : D < ε := by
    rw [hD]; have := min_le_left ε ε₂; linarith
  have hDlt2 : D < ε₂ := by
    rw [hD]; have := min_le_right ε ε₂; linarith
  have hcont : ContinuousOn e (Icc 0 D) := by
    intro x hx
    have hx' := hx
    rw [mem_Icc] at hx'
    rcases eq_or_lt_of_le hx'.1 with h0 | hpos
    · rw [← h0]
      exact hd.differentiableAt.continuousAt.continuousWithinAt
    · have hdx : dist x 0 < ε := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hpos]; linarith [hx'.2]
      have hge : deriv e x < 0 := hε hdx (by show (0:ℝ) < x; exact hpos)
      exact (differentiableAt_of_deriv_ne_zero (ne_of_lt hge)).continuousAt.continuousWithinAt
  have hanti : StrictAntiOn e (Icc 0 D) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) hcont
    intro x hx
    rw [interior_Icc] at hx
    have hdx : dist x 0 < ε := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hx.1]; linarith [hx.2]
    exact hε hdx hx.1
  have hltD : e D < e 0 := hanti (mem_Icc.mpr ⟨le_rfl, hDpos.le⟩)
    (mem_Icc.mpr ⟨hDpos.le, le_rfl⟩) hDpos
  have hle : e 0 ≤ e D := hε₂ (by rw [Real.dist_eq, sub_zero, abs_of_pos hDpos]; exact hDlt2)
  linarith

/-! ### Reindexing unordered edge sums -/


lemma root_bounds : 2.236067977 < Real.sqrt 5 ∧ Real.sqrt 5 < 2.236067978 := by
  constructor
  · apply (Real.lt_sqrt (by norm_num)).mpr; norm_num
  · exact (Real.sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)

lemma exp_c : 1.36208550 < Real.exp pentCos ∧ Real.exp pentCos < 1.36208554 := by
  have hs := root_bounds
  have h1 : (309016994/1000000000:ℝ) ≤ pentCos := by unfold pentCos; linarith [hs.1]
  have h2 : pentCos ≤ (309016995/1000000000:ℝ) := by unfold pentCos; linarith [hs.2]
  have lo := Real.sum_le_exp_of_nonneg (by norm_num : 0 ≤ (309016994/1000000000:ℝ)) 13
  have hi := Real.exp_bound' (by norm_num : 0 ≤ (309016995/1000000000:ℝ)) (by norm_num) (n:=13) (by decide)
  refine ⟨lt_of_lt_of_le (lt_of_lt_of_le ?_ lo) (Real.exp_le_exp.mpr h1),
    lt_of_le_of_lt (Real.exp_le_exp.mpr h2) (lt_of_le_of_lt hi ?_)⟩ <;>
    norm_num [Finset.sum_range_succ,Nat.factorial_succ]

lemma exp_f : 2.24569934 < Real.exp (-pentFar) ∧ Real.exp (-pentFar) < 2.24569940 := by
  have hs := root_bounds
  have h1 : (809016994/1000000000:ℝ) ≤ (-pentFar) := by unfold pentFar; linarith [hs.1]
  have h2 : (-pentFar) ≤ (809016995/1000000000:ℝ) := by unfold pentFar; linarith [hs.2]
  have lo := Real.sum_le_exp_of_nonneg (by norm_num : 0 ≤ (809016994/1000000000:ℝ)) 13
  have hi := Real.exp_bound' (by norm_num : 0 ≤ (809016995/1000000000:ℝ)) (by norm_num) (n:=13) (by decide)
  refine ⟨lt_of_lt_of_le (lt_of_lt_of_le ?_ lo) (Real.exp_le_exp.mpr h1),
    lt_of_le_of_lt (Real.exp_le_exp.mpr h2) (lt_of_le_of_lt hi ?_)⟩ <;>
    norm_num [Finset.sum_range_succ,Nat.factorial_succ]

lemma dformula (s : ℝ) : criticalD (expPot s) =
    s^2 - Real.sqrt 5/2*s*(Real.exp (s*pentCos)-Real.exp (s*pentFar)) := by
  have d (t : ℝ) : HasDerivAt (expPot s) (s * Real.exp (s*t)) t := by
    change HasDerivAt (fun t : ℝ => Real.exp (s*t)) _ t
    convert ((hasDerivAt_id t).const_mul s).exp using 1 <;> simp [mul_comm]
  have dd : deriv (expPot s) = fun t => s*Real.exp (s*t) := funext fun t => (d t).deriv
  have d2 (t : ℝ) : HasDerivAt (fun t : ℝ => s*Real.exp (s*t)) (s*(s*Real.exp (s*t))) t :=
    (d t).const_mul s
  unfold criticalD
  rw [iteratedDeriv_succ,iteratedDeriv_one,dd,(d2 0).deriv]
  simp; ring

lemma signs : -0.025003 < criticalD (expPot 1) ∧ criticalD (expPot 1) < -0.025001 ∧
    0.2948 < criticalD (expPot 2) := by
  obtain ⟨hs,hs'⟩ := root_bounds
  obtain ⟨hc,hc'⟩ := exp_c
  obtain ⟨hf,hf'⟩ := exp_f
  rw [Real.exp_neg] at hf hf'
  have hv := Real.exp_pos pentFar
  have hl : 0.44529556 < Real.exp pentFar := by
    exact (inv_lt_inv₀ hv (by norm_num)).mp (hf'.trans_le (by norm_num))
  have hh : Real.exp pentFar < 0.44529560 := by
    have hb : (0.44529560:ℝ)⁻¹ < (Real.exp pentFar)⁻¹ := (by norm_num : (0.44529560:ℝ)⁻¹ ≤ 2.24569934).trans_lt hf
    exact (inv_lt_inv₀ (by norm_num) hv).mp hb
  rw [dformula,dformula]
  simp only [one_pow,one_mul,mul_one]
  rw [show 2*pentCos = pentCos+pentCos by ring,show 2*pentFar = pentFar+pentFar by ring,
     Real.exp_add,Real.exp_add]
  let u := Real.exp pentCos
  let v := Real.exp pentFar
  have lo : (1.36208550-0.44529560:ℝ) ≤ u-v := by dsimp [u,v]; linarith
  have hi : u-v ≤ (1.36208554-0.44529556:ℝ) := by dsimp [u,v]; linarith
  have hprod₁ := mul_le_mul hs.le lo (by norm_num) (Real.sqrt_nonneg _)
  have hprod₂ := mul_le_mul hs'.le hi (by dsimp [u,v]; linarith) (by norm_num)
  have hsq₁ : u*u ≤ (1.36208554:ℝ)^2 := by dsimp [u]; nlinarith only [pow_le_pow_left₀ (Real.exp_pos _).le hc'.le 2]
  have hsq₂ : (0.44529556:ℝ)^2 ≤ v*v := by dsimp [v]; nlinarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.44529556) hl.le 2]
  have hpos : 0 ≤ u*u-v*v := by
    have hx : v ≤ u := by linarith [lo]
    nlinarith only [pow_le_pow_left₀ (Real.exp_pos _).le hx 2]
  have hprod₃ := mul_le_mul hs'.le (sub_le_sub hsq₁ hsq₂) hpos (by norm_num)
  change _ < 1 - Real.sqrt 5/2*(u-v) ∧ _ ∧ _ < 2^2-Real.sqrt 5/2*2*(u*u-v*v)
  constructor
  · nlinarith only [hprod₂]
  constructor
  · nlinarith only [hprod₁]
  · nlinarith only [hprod₃]

/-- The positive perturbation and its spectral realization. -/
def pert (η t : ℝ) : ℝ := invOne t + η * expPot 2 t
def vpot (η x : ℝ) : ℝ := 2/x + η * Real.exp (2-x)
def vder (η : ℝ) (m : ℕ) (x : ℝ) : ℝ :=
  (-1:ℝ)^m * (2*(m.factorial : ℝ)/x^(m+1) + η*Real.exp (2-x))

lemma v_admissible {η : ℝ} (hη : 0 ≤ η) : Admissible (vpot η) := by
  rw [admissible_iff_sequence]
  refine ⟨⟨1,2,by norm_num,by norm_num,ne_of_gt ?_⟩,vder η,?_,fun m x hx => ⟨?_,?_⟩⟩
  · unfold vpot
    exact add_lt_add_of_lt_of_le (by norm_num)
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by norm_num)) hη)
  · funext x; simp [vder,vpot]
  · have h₁ := (hasDerivAt_const x (2 * (m.factorial:ℝ))).div
      ((hasDerivAt_id' x).pow (m+1)) (by simp [hx.ne'])
    have h₂ := ((hasDerivAt_id' x).const_sub 2).exp.const_mul η
    unfold vder
    convert (h₁.fun_add h₂).const_mul ((-1:ℝ)^m) using 1
    rw [Nat.factorial_succ]
    push_cast
    simp only [Pi.pow_apply,pow_succ]
    field_simp
    ring
  · rw [vder,← mul_assoc,← mul_pow,neg_mul_neg,one_mul,one_pow,one_mul]
    positivity

lemma pert_spec {η : ℝ} (hη : 0 ≤ η) : Spectrum (pert η) := by
  refine ⟨vpot η,v_admissible hη,0,fun t ht => ?_⟩
  unfold pert invOne vpot expPot
  rw [show 2 - (2-2*t) = 2*t by ring,add_zero,show 2-2*t = 2*(1-t) by ring]
  congr 1
  field_simp

lemma exp_spec : Spectrum (expPot 2) := by
  let f (x : ℝ) := Real.exp (2-x)
  let J (m : ℕ) (x : ℝ) := (-1:ℝ)^m * f x
  refine ⟨f,(admissible_iff_sequence f).mpr
    ⟨⟨1,2,by norm_num,by norm_num,ne_of_gt (Real.exp_lt_exp.mpr (by norm_num))⟩,
    J,?_ ,?_⟩,0,fun t ht => ?_⟩
  · funext x; simp [J]
  · intro m x hx
    constructor
    · have ht := ((hasDerivAt_id' x).const_sub 2).exp.const_mul ((-1:ℝ)^m)
      convert ht using 1
      simp [J,f,pow_succ]
    · dsimp [J]
      rw [← mul_assoc,← mul_pow,neg_mul_neg,one_mul,one_pow,one_mul]
      exact (Real.exp_pos _).le
  · unfold f expPot
    rw [add_zero, show 2 - (2 - 2*t)=2*t by ring]

lemma pert_zero : pert 0 = invOne := by ext t; simp [pert]

lemma inv_smooth : ContDiffOn ℝ 2 invOne (Set.Iio 1) := by
  intro t ht
  apply ContDiffAt.contDiffWithinAt
  have h : (1:ℝ)-t ≠ 0 := sub_ne_zero.mpr (ne_of_gt ht)
  unfold invOne
  exact contDiffAt_const.div (contDiffAt_const.sub contDiffAt_id) h

lemma exp_smooth : ContDiff ℝ 2 (expPot 2) := by unfold expPot; fun_prop

lemma pert_smooth (η : ℝ) : ContDiffOn ℝ 2 (pert η) (Set.Iio 1) :=
  inv_smooth.add (contDiffOn_const.mul exp_smooth.contDiffOn)

lemma inv_psd (hB : Minimum (dot invOne) bipyramid) {v : Points 7}
    (hv : Tangent bipyramid v) : 0 ≤ secondVar invOne bipyramid v := by
  have hp := M616Curves.eventually_configuration bipyramid v hB.1 hv
  have hmin : IsLocalMin (fun s => Energy (dot invOne) (sphericalPath bipyramid v s)) 0 := by
    filter_upwards [hp] with t ht
    change Energy _ (sphericalPath bipyramid v 0) ≤ _
    have h0 : sphericalPath bipyramid v 0 = bipyramid := funext fun i => by simp [sphericalPath]
    rw [h0]
    exact hB.2 _ ht
  exact localMin_second_deriv_nonneg hmin
    (M616Curves.hasDerivAt_energy inv_smooth hB.1)
    (M616Curves.hasDerivAt_deriv_energy inv_smooth hB.1)

lemma var_cont {n : ℕ} (f : ℝ → ℝ) (X : Points n) :
    Continuous (secondVar f X) := by
  unfold secondVar edgeD
  fun_prop

lemma var_smul {n : ℕ} (f : ℝ → ℝ) (X v : Points n) (a : ℝ) :
    secondVar f X (a • v) = a^2*secondVar f X v := by
  simp only [secondVar,edgeD,Pi.smul_apply,real_inner_smul_left,real_inner_smul_right,
    norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

lemma var_zero {n : ℕ} (f : ℝ → ℝ) (X : Points n) : secondVar f X 0 = 0 := by
  simpa using var_smul f X 0 0

lemma var_pert {n : ℕ} {X : Points n} (hX : Configuration X) (η : ℝ) (v : Points n) :
    secondVar (pert η) X v = secondVar invOne X v + η*secondVar (expPot 2) X v := by
  simp only [secondVar,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => ?_
  let t := ⟪X i,X j⟫
  have ht : t < 1 :=
    (inner_lt_one_iff_real_of_norm_eq_one (hX.2 i) (hX.2 j)).mpr
      (hX.1.ne (Finset.mem_filter.mp hj).2.ne)
  have hd1 : deriv (pert η) t = deriv invOne t + η*deriv (expPot 2) t := by
    exact (((inv_smooth.contDiffAt (isOpen_Iio.mem_nhds ht)).differentiableAt
      (by norm_num)).hasDerivAt.add
      (((exp_smooth.differentiable (by norm_num) t).hasDerivAt).const_mul η)).deriv
  have heq : deriv (pert η) =ᶠ[𝓝 t]
      fun s => deriv invOne s + η*deriv (expPot 2) s := by
    filter_upwards [isOpen_Iio.mem_nhds ht] with s hs
    exact (((inv_smooth.contDiffAt (isOpen_Iio.mem_nhds hs)).differentiableAt
      (by norm_num)).hasDerivAt.add
      (((exp_smooth.differentiable (by norm_num) s).hasDerivAt).const_mul η)).deriv
  have hi : ContDiffAt ℝ 2 invOne t := inv_smooth.contDiffAt (isOpen_Iio.mem_nhds ht)
  have hi' : ContDiffAt ℝ 1 (deriv invOne) t := hi.derivWithin (m:=1) (by norm_num)
  have he : ContDiffAt ℝ 2 (expPot 2) t := exp_smooth.contDiffAt
  have he' : ContDiffAt ℝ 1 (deriv (expPot 2)) t := he.derivWithin (m:=1) (by norm_num)
  have hinv := (hi'.differentiableAt (by norm_num)).hasDerivAt
  have hexp := (he'.differentiableAt (by norm_num)).hasDerivAt
  have hd2 : iteratedDeriv 2 (pert η) t =
      iteratedDeriv 2 invOne t + η*iteratedDeriv 2 (expPot 2) t := by
    simp only [show (2:ℕ)=1+1 by decide,iteratedDeriv_succ]
    exact ((hinv.add (hexp.const_mul η)).congr_of_eventuallyEq heq).deriv
  change iteratedDeriv 2 (pert η) t * _ + deriv (pert η) t * _ =
    iteratedDeriv 2 invOne t * _ + deriv invOne t * _ +
    η * (iteratedDeriv 2 (expPot 2) t * _ + deriv (expPot 2) t * _)
  rw [hd1,hd2]
  ring

lemma exp_on_kernel (h10 : M610) {v : Points 7} (hv : inPentSlice v)
    (hv0 : v ≠ 0) (hk : secondVar invOne bipyramid v = 0) :
    0 < secondVar (expPot 2) bipyramid v := by
  obtain ⟨z,rfl⟩ := (h10.2.2.2 v hv).mp hk
  have hmode : z.1^2+z.2^2 > 0 := by
    by_contra! h
    have h₁ : z.1 = 0 := by nlinarith [sq_nonneg z.2]
    have h₂ : z.2 = 0 := by nlinarith [sq_nonneg z.1]
    apply hv0
    funext i
    simp [criticalMode,h₁,h₂,xyz]
  have h0 : inStableBlock (0 : Points 7) := by simp [inStableBlock,inPentSlice,Tangent]
  have he := (h10.1 _ exp_spec).2 z 0 h0
  rw [add_zero,var_zero,add_zero] at he
  rw [he]
  exact mul_pos (mul_pos (by norm_num) (by linarith [signs.2.2])) hmode

def sliceUnit : Set (Points 7) := {v | inPentSlice v ∧ ‖v‖ = 1}

lemma slice_closed : IsClosed sliceUnit := by
  have ht : IsClosed {v : Points 7 | Tangent bipyramid v} := by
    unfold Tangent
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_eq (by fun_prop) continuous_const
  have hr : IsClosed {v : Points 7 | ∀ r, Rotational bipyramid r →
      (∑ i, ⟪v i,r i⟫) = 0} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun r => isClosed_iInter fun _ =>
      isClosed_eq (by fun_prop) continuous_const
  exact (ht.inter hr).inter (isClosed_eq continuous_norm continuous_const)

lemma slice_compact : IsCompact sliceUnit := by
  refine (isCompact_closedBall (0 : Points 7) 1).of_isClosed_subset slice_closed ?_
  intro v hv
  exact Metric.mem_closedBall.mpr (by rw [dist_zero_right,hv.2])

lemma var_uniform (hB : Configuration bipyramid) (h10 : M610)
    (hp : ∀ v, Tangent bipyramid v → 0 ≤ secondVar invOne bipyramid v) :
    ∃ ε > 0, ∀ η ∈ Set.Ioo (0:ℝ) ε, ∀ v ∈ sliceUnit,
      0 < secondVar (pert η) bipyramid v := by
  let A := secondVar invOne bipyramid
  let B := secondVar (expPot 2) bipyramid
  let K := sliceUnit ∩ {v | B v ≤ 0}
  have hK : IsCompact K := slice_compact.inter_right (isClosed_le (var_cont _ _) continuous_const)
  by_cases hne : K.Nonempty
  · obtain ⟨p,hpK,hpmin⟩ := hK.exists_isMinOn hne (f := A) (var_cont _ _).continuousOn
    obtain ⟨q,hqK,hqmin⟩ := hK.exists_isMinOn hne (var_cont _ _).continuousOn
      (f := B)
    have dh : 0 < A p := by
      refine lt_of_le_of_ne (hp p hpK.1.1.1) ?_
      intro h
      have hp0 : p ≠ 0 := by intro hh; simpa [hh] using hpK.1.2
      exact (not_lt_of_ge hpK.2) (exp_on_kernel h10 hpK.1.1 hp0 h.symm)
    let C := 1 + |B q|
    have hC : 0 < C := by dsimp [C]; positivity
    refine ⟨A p/C,div_pos dh hC,?_⟩
    intro η hη v hv
    rw [var_pert hB]
    change 0 < A v + η * B v
    by_cases hb : 0 < B v
    · exact add_pos_of_nonneg_of_pos (hp v hv.1.1) (mul_pos hη.1 hb)
    have hvK : v ∈ K := ⟨hv,le_of_not_gt hb⟩
    have hmin : A p ≤ A v := hpmin hvK
    have hmin' : B q ≤ B v := hqmin hvK
    have hη' := (lt_div_iff₀ hC).mp hη.2
    have hcB : -C ≤ B v := by
      dsimp [C]
      linarith [neg_abs_le (B q)]
    have hx : η * (-C) ≤ η*B v := mul_le_mul_of_nonneg_left hcB hη.1.le
    rw [mul_neg] at hx
    linarith only [hmin,hη',hx]
  · refine ⟨1,zero_lt_one,?_⟩
    intro η hη v hv
    rw [var_pert hB]
    have hb : 0 < B v := by
      by_contra! hb
      exact hne ⟨v,hv,hb⟩
    exact add_pos_of_nonneg_of_pos (hp v hv.1.1) (mul_pos hη.1 hb)

end Sphere.Proofs.M616Aux


noncomputable section
namespace Sphere.Proofs.M616Aux
open Sphere.Tasks
open scoped RealInnerProductSpace BigOperators

private lemma shapeLip {n : ℕ} : LipschitzWith 1 (shape (n:=n)) := by
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro X Y
  simp only [NNReal.coe_one,one_mul]
  refine (shape_dist_le_iff X Y dist_nonneg).mpr
    ⟨LinearIsometryEquiv.refl ℝ E,Equiv.refl _,fun i => ?_⟩
  exact (dist_eq_norm _ _).symm.le.trans (dist_le_pi_dist X Y i)

lemma outer_gap (hb : UniqueMin invOne bipyramid) (r : ℝ) (hr : 0 < r) :
    ∃ ε > 0, ∀ X : Points 7, Configuration X → r ≤ dist (shape X) (shape bipyramid) →
      Energy (dot invOne) bipyramid + ε ≤ Energy (dot invOne) X := by
  classical
  let F := Energy (n:=7) (dot invOne)
  let C := |F bipyramid| + 1
  have hC : 0 < C := by dsimp [C]; linarith [abs_nonneg (F bipyramid)]
  have hB : F bipyramid + 1 ≤ C := by dsimp [C]; linarith [le_abs_self (F bipyramid)]
  let U := {X : Points 7 | ∀ i, ‖X i‖ = 1}
  let D := {X : Points 7 | ∀ i j, i < j → 1/C ≤ 1 - ⟪X i, X j⟫}
  let R := {X : Points 7 | r ≤ dist (shape X) (shape bipyramid)}
  let S := U ∩ D ∩ R
  have hu : IsCompact U := by
    have hs : IsCompact {x : E | ‖x‖ = 1} := by
      simpa only [Metric.sphere, dist_zero_right] using isCompact_sphere (0 : E) 1
    exact isCompact_pi_infinite (s := fun _ : Fin 7 => {x : E | ‖x‖ = 1}) (fun _ => hs)
  have edge (i j : Fin 7) : Continuous (fun X : Points 7 => (⟪X i, X j⟫ : ℝ)) :=
    (continuous_apply i).inner (continuous_apply j)
  have hd : IsClosed D := by
    change IsClosed {X : Points 7 | ∀ i j, i < j → 1/C ≤ 1 - ⟪X i, X j⟫}
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
      isClosed_le continuous_const (continuous_const.sub (edge i j))
  have hR : IsClosed R := isClosed_le continuous_const (shapeLip.continuous.dist continuous_const)
  have hs : IsCompact S := (hu.inter_right hd).inter_right hR
  have hdpos := one_div_pos.mpr hC
  have cfg {X : Points 7} (hx : X ∈ S) : Configuration X := by
    have sep (a b : Fin 7) (hab : a < b) : X a ≠ X b := by
      intro he
      have hh := hx.1.2 a b hab
      rw [he, real_inner_self_eq_norm_sq, hx.1.1 b, one_pow, sub_self] at hh
      exact hdpos.not_ge hh
    refine ⟨?_, hx.1.1⟩
    intro i j he
    rcases lt_trichotomy i j with h|h|h
    · exact (sep i j h he).elim
    · exact h
    · exact (sep j i h he.symm).elim
  have cont : ContinuousOn F S := by
    unfold F Energy
    apply continuousOn_finsetSum
    intro i _
    apply continuousOn_finsetSum
    intro j hj
    change ContinuousOn (fun X : Points 7 => 1 / (1 - ⟪X i, X j⟫)) S
    apply continuousOn_const.div (continuous_const.sub (edge i j)).continuousOn
    intro X hX
    exact (hdpos.trans_le (hX.1.2 i j (Finset.mem_filter.mp hj).2)).ne'
  have low {X : Points 7} (hx : Configuration X) (hdist : X ∈ R) (he : F X ≤ C) : X ∈ S := by
    refine ⟨⟨hx.2, ?_⟩, hdist⟩
    have pos (i j : Fin 7) (hij : i < j) : 0 < 1 - ⟪X i, X j⟫ := by
      have h := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hx.1.ne hij.ne)))
      rw [norm_sub_sq_real, hx.2 i, hx.2 j] at h
      linarith
    let f := fun i j : Fin 7 => dot invOne (X i) (X j)
    let J := fun i : Fin 7 => Finset.univ.filter (fun j => i < j)
    have non (i j : Fin 7) (hj : j ∈ J i) : 0 ≤ f i j :=
      (one_div_pos.mpr (pos i j (Finset.mem_filter.mp hj).2)).le
    intro i j hij
    have h1 : f i j ≤ ∑ k ∈ J i, f i k := Finset.single_le_sum (non i) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩)
    have h2 : (∑ k ∈ J i, f i k) ≤ F X := Finset.single_le_sum (fun a _ => Finset.sum_nonneg (non a)) (Finset.mem_univ i)
    have h3 : 1/(1-⟪X i,X j⟫) ≤ C := h1.trans (h2.trans he)
    exact (div_le_iff₀ hC).mpr (by simpa [mul_comm] using (div_le_iff₀ (pos i j hij)).mp h3)
  by_cases hn : S.Nonempty
  · obtain ⟨Y,hY,hmin⟩ := hs.exists_isMinOn hn cont
    have hlt : F bipyramid < F Y := by
      by_contra! h
      have eq := hb.2 Y ⟨cfg hY, fun Z hZ => h.trans (hb.1.2 Z hZ)⟩
      have hdist := hY.2
      change r ≤ dist (shape Y) (shape bipyramid) at hdist
      rw [eq,dist_self] at hdist
      exact hr.not_ge hdist
    refine ⟨min 1 (F Y - F bipyramid), lt_min zero_lt_one (sub_pos.mpr hlt), ?_⟩
    intro X hX hdist
    by_cases he : F X ≤ C
    · have hh : F Y ≤ F X := hmin (low hX hdist he)
      change F bipyramid + _ ≤ F X
      linarith [min_le_right (1:ℝ) (F Y - F bipyramid)]
    · change F bipyramid + _ ≤ F X
      exact (add_le_add_right (min_le_left ..) _).trans (hB.trans (le_of_not_ge he))
  · refine ⟨1,zero_lt_one,?_⟩
    intro X hX hdist
    exact hB.trans (le_of_not_ge (fun he => hn ⟨X, low hX hdist he⟩))

end Sphere.Proofs.M616Aux


noncomputable section
namespace Sphere.Proofs.M616Aux
open Sphere.Tasks
open scoped RealInnerProductSpace BigOperators

lemma nearest_horizontal (Y : Points 7) :
    ∃ Z ∈ Copies Y,
      (∀ W ∈ Copies Y, ∑ i, ‖Z i - bipyramid i‖ ^ 2 ≤ ∑ i, ‖W i - bipyramid i‖ ^ 2) ∧
      ∀ v, Rotational bipyramid v → ∑ i, ⟪(Z - bipyramid) i, v i⟫ = 0 := by
  classical
  let F (W : Points 7) : ℝ := ∑ i, ‖W i - bipyramid i‖ ^ 2
  have hc : Continuous F :=
    continuous_finsetSum _ fun i _ => ((continuous_apply i).sub continuous_const).norm.pow _
  obtain ⟨Z, hZ, hmin⟩ := (copies_compact Y).exists_isMinOn ⟨Y, self_mem_copies Y⟩ hc.continuousOn
  refine ⟨Z, hZ, fun W hW => hmin hW, ?_⟩
  intro v
  rintro ⟨A, hskew, hv⟩
  let B : E →L[ℝ] E := A.toContinuousLinearMap
  have hB : star B = -B := by
    rw [ContinuousLinearMap.star_eq_adjoint]
    apply ContinuousLinearMap.ext
    intro x
    apply ext_inner_right ℝ
    intro y
    simp only [ContinuousLinearMap.adjoint_inner_left, neg_apply, inner_neg_left]
    change ⟪x, A y⟫ = -⟪A x, y⟫
    linarith only [hskew x y]
  let : NormedAlgebra ℚ (E →L[ℝ] E) := NormedAlgebra.restrictScalars ℚ ℝ _
  have hu (t : ℝ) : NormedSpace.exp (t • B) ∈ unitary (E →L[ℝ] E) :=
    NormedSpace.exp_mem_unitary_of_mem_skewAdjoint (skewAdjoint.mem_iff.mpr (by
      rw [star_smul, star_trivial, hB, smul_neg]))
  let Q (t : ℝ) : O := Unitary.linearIsometryEquiv ⟨_, hu t⟩
  let curve (t : ℝ) (i : Fin 7) : E := (NormedSpace.exp (t • B)) (Z i)
  have hcurve (t : ℝ) : curve t ∈ Copies Y := by
    obtain ⟨P, σ, hP⟩ := hZ
    exact ⟨P.trans (Q t), σ, fun i => by
      change (NormedSpace.exp (t • B)) (Z i) = (NormedSpace.exp (t • B)) (P (Y (σ i)))
      rw [hP i]⟩
  have hex : NormedSpace.exp ((0 : ℝ) • B) = 1 := by
    rw [zero_smul ℝ B, NormedSpace.exp_zero]
  have hzero : curve 0 = Z := by
    funext i
    change (NormedSpace.exp ((0 : ℝ) • B)) (Z i) = Z i
    rw [hex]
    rfl
  have hd (i : Fin 7) : HasDerivAt (fun t => curve t i) (B (Z i)) 0 := by
    have he : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • B)) B 0 := by
      have h := hasDerivAt_exp_smul_const B (0 : ℝ)
      rw [hex, one_mul] at h
      exact h
    let ev := ContinuousLinearMap.apply ℝ E (Z i)
    simpa [curve, ev, Function.comp_def] using ev.hasFDerivAt.comp_hasDerivAt 0 he
  have hm : IsLocalMin (fun t => F (curve t)) 0 := by
    apply Filter.Eventually.of_forall
    intro t
    change F (curve 0) ≤ F (curve t)
    rw [hzero]
    exact hmin (hcurve t)
  have hderiv : HasDerivAt (fun t => F (curve t))
      (∑ i, 2 * ⟪Z i - bipyramid i, B (Z i)⟫) 0 := by
    unfold F
    apply HasDerivAt.fun_sum
    intro i _
    simpa only [hzero] using ((hd i).sub_const (bipyramid i)).norm_sq
  have hg := hm.deriv_eq_zero
  rw [hderiv.deriv] at hg
  have he (i : Fin 7) : ⟪Z i - bipyramid i, B (Z i)⟫ = ⟪(Z - bipyramid) i, v i⟫ := by
    change ⟪Z i - bipyramid i, A (Z i)⟫ = ⟪Z i - bipyramid i, v i⟫
    let w := Z i - bipyramid i
    have hh : ⟪w, A w⟫ = 0 := by
      have hs := hskew w w
      have heq : ⟪A w,w⟫ = ⟪w,A w⟫ := real_inner_comm _ _
      linarith only [hs, heq]
    rw [hv i]
    apply sub_eq_zero.mp
    simpa only [w, map_sub, inner_sub_right] using hh
  simp only [he, ← Finset.mul_sum] at hg
  exact (mul_eq_zero.mp hg).resolve_left (by norm_num)

end Sphere.Proofs.M616Aux


namespace Sphere.Proofs.M616Aux
open Sphere.Tasks

def rem2 (f : ℝ → ℝ) (a b : ℝ) : ℝ :=
  iteratedDeriv 2 f a / 2 +
    (f b - (f a + (b-a)*deriv f a + (b-a)^2/2*iteratedDeriv 2 f a))/(b-a)^2

lemma rem2_eq (f : ℝ → ℝ) (a b : ℝ) :
    f b - f a = deriv f a * (b-a) + rem2 f a b * (b-a)^2 := by
  by_cases h : b=a
  · simp [h]
  · unfold rem2
    field_simp [sub_ne_zero.mpr h]
    ring

@[simp] lemma rem2_self (f : ℝ → ℝ) (a : ℝ) :
    rem2 f a a = iteratedDeriv 2 f a / 2 := by simp [rem2]

lemma rem2_cont {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Set.Iio 1))
    {a : ℝ} (ha : a < 1) : ContinuousAt (rem2 f a) a := by
  have h := Real.taylor_tendsto (n:=2) (convex_Iio (1:ℝ)) ha hf
  rw [nhdsWithin_eq_nhds.mpr (isOpen_Iio.mem_nhds ha)] at h
  have ht (b : ℝ) : taylorWithinEval f 2 (Set.Iio 1) a b =
      f a + (b-a)*deriv f a + (b-a)^2/2*iteratedDeriv 2 f a := by
    rw [taylorWithinEval_succ f 1 (Set.Iio 1) a b,
      taylorWithinEval_succ f 0 (Set.Iio 1) a b,taylor_within_zero_eval]
    have hd : ContDiffAt ℝ 2 f a := hf.contDiffAt (isOpen_Iio.mem_nhds ha)
    have h₁ : iteratedDerivWithin (0+1) f (Set.Iio (1:ℝ)) a = iteratedDeriv 1 f a :=
      iteratedDerivWithin_eq_iteratedDeriv isOpen_Iio.uniqueDiffOn (hd.of_le (by norm_num)) ha
    have h₂ : iteratedDerivWithin (1+1) f (Set.Iio (1:ℝ)) a = iteratedDeriv 2 f a :=
      iteratedDerivWithin_eq_iteratedDeriv isOpen_Iio.uniqueDiffOn hd ha
    rw [h₁,h₂]
    simp only [iteratedDeriv_one,smul_eq_mul]
    norm_num <;> (try ring) <;> simp
  simp only [ht] at h
  change Tendsto (fun b => rem2 f a b) (𝓝 a) (𝓝 (rem2 f a a))
  rw [rem2_self]
  exact (by simpa only [rem2,add_zero] using
    ((tendsto_const_nhds (x:= (iteratedDeriv 2 f a / 2))).add h))

def edgeSloped {n : ℕ} (X v : Points n) (r : ℝ) (i j : Fin n) : ℝ :=
  edgeD X v i j + r * ⟪v i,v j⟫

def Qenergy {n : ℕ} (f : ℝ → ℝ) (X : Points n) (p : ℝ × Points n) : ℝ :=
  ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => i < j),
    let d := edgeSloped X p.2 p.1 i j
    let a := ⟪X i,X j⟫
    2 * rem2 f a (a+p.1*d) * d^2 +
      deriv f a * (2*⟪p.2 i,p.2 j⟫ - a*(‖p.2 i‖^2+‖p.2 j‖^2))

lemma Qenergy_zero {n : ℕ} (f : ℝ → ℝ) (X v : Points n) :
    Qenergy f X (0,v) = secondVar f X v := by
  unfold Qenergy secondVar
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [edgeSloped,zero_mul,add_zero,rem2_self]
  ring

private lemma continuousAt_sumR {α ι : Type*} [TopologicalSpace α]
    {a : α} {g : ι → α → ℝ} (s : Finset ι)
    (h : ∀ i ∈ s, ContinuousAt (g i) a) :
    ContinuousAt (fun x => ∑ i ∈ s, g i x) a := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (continuousAt_const (y:= (0:ℝ)) : ContinuousAt _ a)
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self _ _)).add (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

lemma Qenergy_cont {n : ℕ} {f : ℝ → ℝ} {X : Points n}
    (hf : ContDiffOn ℝ 2 f (Set.Iio 1)) (hX : Configuration X) (v : Points n) :
    ContinuousAt (Qenergy f X) (0,v) := by
  unfold Qenergy
  apply continuousAt_sumR
  intro i _
  apply continuousAt_sumR
  intro j hj
  let a := ⟪X i,X j⟫
  have ha : a < 1 :=
    (inner_lt_one_iff_real_of_norm_eq_one (hX.2 i) (hX.2 j)).mpr
      (hX.1.ne (Finset.mem_filter.mp hj).2.ne)
  let d (p : ℝ × Points n) := edgeSloped X p.2 p.1 i j
  have hd : Continuous d := by unfold d edgeSloped edgeD; fun_prop
  have hc : Continuous (fun p => a + p.1 * d p) := by fun_prop
  have hrem : ContinuousAt (rem2 f a) (a + (0:ℝ) * d (0,v)) := by
    simpa using rem2_cont hf ha
  have hh : ContinuousAt (fun p : ℝ × Points n => rem2 f a (a + p.1*d p)) (0,v) :=
    ContinuousAt.comp' (f := fun p : ℝ × Points n => a + p.1*d p)
      (g := rem2 f a) hrem hc.continuousAt
  have h₂ : ContinuousAt (fun p : ℝ × Points n => deriv f a *
      (2*⟪p.2 i,p.2 j⟫-a*(‖p.2 i‖^2+‖p.2 j‖^2))) (0,v) := by fun_prop
  exact ((continuousAt_const (y:= (2:ℝ))).mul hh |>.mul (hd.continuousAt.pow 2)).add h₂

lemma radial_unit {n : ℕ} {X v : Points n} (r : ℝ)
    (hX : UnitPoints X) (hY : UnitPoints (X+r•v)) (i : Fin n) :
    2*r*⟪X i,v i⟫ + r^2*‖v i‖^2 = 0 := by
  have hh := congrArg (fun x : ℝ => x^2) (hY i)
  simp only [Pi.add_apply,Pi.smul_apply,norm_add_sq_real,real_inner_smul_right,norm_smul,
    Real.norm_eq_abs,mul_pow,sq_abs,hX i,one_pow] at hh
  nlinarith only [hh]

lemma Qenergy_identity {n : ℕ} {f : ℝ → ℝ} {X v : Points n} (r : ℝ)
    (hX : UnitPoints X) (hY : UnitPoints (X+r•v)) (hF : Stationary f X) :
    2*(Energy (dot f) (X+r•v)-Energy (dot f) X) = r^2 * Qenergy f X (r,v) := by
  let u : Points n := fun i => (r • v) i + (r^2/2*‖v i‖^2) • X i
  have hu : Tangent X u := by
    intro i
    dsimp [u]
    simp only [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hX i]
    nlinarith only [radial_unit r hX hY i]
  have hz := hF u hu
  have haux :
      2*(Energy (dot f) (X+r•v)-Energy (dot f) X) =
        r^2 * Qenergy f X (r,v) + 2*firstVar f X u := by
    simp only [Energy,dot,Qenergy,firstVar,Finset.mul_sum,← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have ht : ⟪(X+r•v) i,(X+r•v) j⟫ =
        ⟪X i,X j⟫+r*edgeSloped X v r i j := by
      simp only [Pi.add_apply,Pi.smul_apply,inner_add_left,inner_add_right,
        real_inner_smul_left,real_inner_smul_right,edgeSloped,edgeD]
      ring
    rw [ht,rem2_eq f ⟪X i,X j⟫]
    simp only [edgeSloped,edgeD,u,Pi.smul_apply,
      inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right]
    ring
  simpa [hz] using haux

end Sphere.Proofs.M616Aux

namespace Sphere.Proofs.M616Aux
open Sphere.Tasks

lemma skew_diag {A : E →ₗ[ℝ] E}
    (hA : ∀ x y : E, ⟪A x,y⟫+⟪x,A y⟫=0) (x : E) : ⟪x,A x⟫ = 0 := by
  have h := hA x x
  have eq : ⟪A x,x⟫ = ⟪x,A x⟫ := real_inner_comm _ _
  linarith only [h, eq]

lemma rot_tangent {n : ℕ} {X r : Points n} (hr : Rotational X r) : Tangent X r := by
  obtain ⟨A,hA,hR⟩ := hr
  intro i
  rw [hR]
  exact skew_diag hA _

lemma rot_add {n : ℕ} {X r : Points n} {f : ℝ → ℝ} (v : Points n)
    (hX : UnitPoints X) (hS : Stationary f X) (hr : Rotational X r) :
    secondVar f X (v+r) = secondVar f X v := by
  obtain ⟨A,hA,hR⟩ := hr
  let z (i : Fin n) : E := (2:ℝ) • v i + r i
  let u (i : Fin n) : E := - A (z i) - ⟪r i,z i⟫ • X i
  have hu : Tangent X u := by
    intro i
    dsimp only [u]
    simp only [inner_sub_right,inner_neg_right,real_inner_smul_right,
      real_inner_self_eq_norm_sq,hX i,one_pow,mul_one]
    rw [hR i]
    linarith only [hA (X i) (z i)]
  have hs := hS u hu
  have he : secondVar f X (v+r) = secondVar f X v + firstVar f X u := by
    simp only [secondVar,firstVar,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hD : edgeD X (v+r) i j = edgeD X v i j := by
      simp only [edgeD,Pi.add_apply,inner_add_left,inner_add_right,hR]
      linarith only [hA (X i) (X j)]
    rw [hD]
    simp only [Pi.add_apply, norm_add_sq_real]
    simp only [edgeD,u,z,inner_sub_left,inner_sub_right,inner_neg_left,
      inner_neg_right,real_inner_smul_left,real_inner_smul_right,inner_add_left,inner_add_right,
      real_inner_self_eq_norm_sq]
    have H₁ : -⟪A ((2:ℝ) • v i + r i), X j⟫ =
        2*⟪v i,r j⟫+⟪r i,r j⟫ := by
      have h := hA ((2:ℝ) • v i + r i) (X j)
      simp only [← hR j, inner_add_left, real_inner_smul_left] at h
      linarith only [h]
    have H₂ : -⟪X i,A ((2:ℝ) • v j + r j)⟫ =
        2*⟪r i,v j⟫+⟪r i,r j⟫ := by
      rw [hR i]
      have h := hA (X i) ((2:ℝ) • v j + r j)
      simp only [inner_add_right,real_inner_smul_right] at h
      linarith only [h]
    rw [H₁,H₂,real_inner_comm (r i) (v i),real_inner_comm (r j) (v j)]
    ring
  simpa [hs] using he

abbrev Hilb (n : ℕ) := PiLp 2 (fun _ : Fin n => E)

def rotSpace {n : ℕ} (X : Points n) : Submodule ℝ (Hilb n) where
  carrier := {u | Rotational X u.ofLp}
  zero_mem' := ⟨0,by simp,fun _ => rfl⟩
  add_mem' := by
    rintro a b ⟨A,hA,h₁⟩ ⟨B,hB,h₂⟩
    refine ⟨A+B,?_,?_⟩
    · intro x y
      simp only [LinearMap.add_apply,inner_add_left,inner_add_right]
      linarith only [hA x y,hB x y]
    · intro i
      change a.ofLp i+b.ofLp i = A (X i)+B (X i)
      rw [h₁,h₂]
  smul_mem' := by
    rintro c a ⟨A,hA,h₁⟩
    refine ⟨c • A,?_,?_⟩
    · intro x y
      simp only [LinearMap.smul_apply,real_inner_smul_left,real_inner_smul_right,← mul_add,hA,mul_zero]
    · intro i
      change c • a.ofLp i = c • A (X i)
      rw [h₁]

lemma slice_decomp {v : Points 7} (hv : Tangent bipyramid v) :
    ∃ u r : Points 7, v = u+r ∧ inPentSlice u ∧ Rotational bipyramid r := by
  let K := rotSpace bipyramid
  let V : Hilb 7 := WithLp.toLp 2 v
  let R : Hilb 7 := K.starProjection V
  let U := V-R
  have hR : R ∈ K := K.orthogonalProjectionOnto V |>.property
  have hU : U ∈ Kᗮ := Submodule.sub_starProjection_mem_orthogonal (K:=K) V
  have hr : Rotational bipyramid R.ofLp := hR
  refine ⟨U.ofLp,R.ofLp,?_,⟨?_,?_⟩,hr⟩
  · change v = ((V-R)+R).ofLp
    simp [V]
  · intro i
    change ⟪bipyramid i,v i-R.ofLp i⟫=0
    simp [inner_sub_right,hv i,rot_tangent hr i]
  · intro x hx
    have hh := Submodule.inner_left_of_mem_orthogonal
      (show WithLp.toLp 2 x ∈ K from hx) hU
    simpa [PiLp.inner_apply] using hh

private lemma normalized_in_sliceUnit {u : Points 7} (hu : inPentSlice u) (hu0 : u ≠ 0) :
    ‖u‖⁻¹ • u ∈ sliceUnit := by
  have hn : 0 < ‖u‖ := norm_pos_iff.mpr hu0
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i
    simp only [Pi.smul_apply, real_inner_smul_right, hu.1 i, mul_zero]
  · intro a ha
    simp only [Pi.smul_apply, real_inner_smul_left, ← Finset.mul_sum, hu.2 a ha, mul_zero]
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn), inv_mul_cancel₀ hn.ne']

private lemma positive_of_nonzero_slice {f : ℝ → ℝ}
    (h : ∀ v ∈ sliceUnit, 0 < secondVar f bipyramid v)
    {u : Points 7} (hu : inPentSlice u) (hu0 : u ≠ 0) : 0 < secondVar f bipyramid u := by
  have hp := h (‖u‖⁻¹ • u) (normalized_in_sliceUnit hu hu0)
  have hv := var_smul f bipyramid u (‖u‖⁻¹)
  have hp' : 0 < (‖u‖⁻¹)^2 * secondVar f bipyramid u := by
    rw [← hv]
    exact hp
  exact pos_of_mul_pos_right hp' (sq_nonneg (‖u‖⁻¹))

lemma positive_nondeg {f : ℝ → ℝ}
    (hS : Stationary f bipyramid) (hC : UnitPoints bipyramid)
    (h : ∀ v ∈ sliceUnit, 0 < secondVar f bipyramid v) : Nondegenerate f bipyramid := by
  intro v hv hrot
  obtain ⟨u,r,he,hu,hr⟩ := slice_decomp hv
  have hu0 : u ≠ 0 := by
    intro hn
    apply hrot
    have he' : v = r := he.trans ((congrArg (· + r) hn).trans (zero_add r))
    exact he'.symm ▸ hr
  exact (he ▸ rot_add u hC hS hr).symm ▸ positive_of_nonzero_slice h hu hu0

end Sphere.Proofs.M616Aux




namespace Sphere.Proofs.M616Aux
open Sphere.Tasks

lemma same_energy {n : ℕ} (f : ℝ → ℝ) {X Y : Points n}
    (h : shape X = shape Y) : Energy (dot f) X = Energy (dot f) Y :=
  Sphere.energy_eq_of_shape_eq _ (fun x y => by simp [dot,real_inner_comm x y])
    (fun Q x y => by simp [dot,Q.inner_map_map]) h

lemma aligned_cfg {n : ℕ} {X Y : Points n} (hx : X ∈ Copies Y)
    (hY : Configuration Y) : Configuration X := by
  obtain ⟨Q,σ,h⟩ := hx
  have hw : X = fun i => Q (Y (σ i)) := funext h
  rw [hw]
  exact ⟨Q.injective.comp (hY.1.comp σ.injective),fun i => by rw [Q.norm_map,hY.2]⟩

lemma sqdist_near {Y Z : Points 7} {r : ℝ} (hr : 0 ≤ r)
    (hd : dist (shape Y) (shape bipyramid) ≤ r)
    (hz : ∀ W ∈ Copies Y, (∑ i, ‖Z i - bipyramid i‖^2) ≤ ∑ i, ‖W i - bipyramid i‖^2) :
    ‖Z-bipyramid‖ ≤ 3*r := by
  rw [dist_comm] at hd
  obtain ⟨Q,σ,h⟩ := (shape_dist_le_iff bipyramid Y hr).mp hd
  let W : Points 7 := fun i => Q (Y (σ i))
  have hW : W ∈ Copies Y := ⟨Q,σ,fun _ => rfl⟩
  have hsum : (∑ i, ‖Z i - bipyramid i‖^2) ≤ 7*r^2 := by
    calc
      _ ≤ ∑ i, ‖W i - bipyramid i‖^2 := hz W hW
      _ ≤ ∑ _i : Fin 7, r^2 := by
        apply Finset.sum_le_sum
        intro i _
        exact pow_le_pow_left₀ (norm_nonneg _) (by rw [norm_sub_rev]; exact h i) 2
      _ = _ := by simp
  rw [← dist_eq_norm]
  refine (dist_pi_le_iff (by positivity : 0 ≤ 3*r)).mpr fun i => ?_
  rw [dist_eq_norm]
  have hb : ‖Z i - bipyramid i‖^2 ≤ ∑ j, ‖Z j - bipyramid j‖^2 :=
    Finset.single_le_sum (f := fun j : Fin 7 => ‖Z j-bipyramid j‖^2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity : (0:ℝ) ≤ 3*r)).mp
  nlinarith only [hb.trans hsum, sq_nonneg r]

lemma config_local_strict {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Set.Iio 1))
    (hB : Configuration bipyramid) (hS : Stationary f bipyramid)
    (hP : ∀ v ∈ sliceUnit, 0 < secondVar f bipyramid v) :
    ∃ ε > 0, ∀ Y : Points 7, Configuration Y →
      dist (shape Y) (shape bipyramid) < ε → shape Y ≠ shape bipyramid →
      Energy (dot f) bipyramid < Energy (dot f) Y := by
  by_contra! hn
  let d (n : ℕ) := 1 / ((n : ℝ)+1)
  have hd (n : ℕ) : 0 < d n := by dsimp [d]; positivity
  choose Y hY hdist hne hbad using fun n : ℕ => hn (d n) (hd n)
  choose Z hZ hmin hortho using fun n : ℕ => nearest_horizontal (Y n)
  have hEq (n : ℕ) : shape (Z n) = shape (Y n) :=
    (shape_eq_iff _ _).mpr (hZ n)
  let ρ (n : ℕ) := ‖Z n - bipyramid‖
  have hρ (n : ℕ) : 0 < ρ n := by
    apply norm_pos_iff.mpr
    intro h
    apply hne n
    rw [← hEq n, sub_eq_zero.mp h]
  let v (n : ℕ) : Points 7 := (ρ n)⁻¹ • (Z n-bipyramid)
  have hunit (n : ℕ) : ‖v n‖ = 1 := by
    rw [show v n = (ρ n)⁻¹ • (Z n-bipyramid) by rfl,
      norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (hρ n))]
    exact inv_mul_cancel₀ (hρ n).ne'
  have hZv (n : ℕ) : Z n = bipyramid+ρ n • v n := by
    dsimp [v]
    rw [smul_inv_smul₀ (hρ n).ne',add_comm bipyramid,sub_add_cancel]
  have hZc (n : ℕ) : Configuration (Z n) := aligned_cfg (hZ n) (hY n)
  have he (n : ℕ) : Qenergy f bipyramid (ρ n,v n) ≤ 0 := by
    have h := Qenergy_identity (f:=f) (v:=v n) (ρ n) hB.2
      (by rw [← hZv]; exact (hZc n).2) hS
    rw [← hZv,same_energy f (hEq n)] at h
    by_contra! hz
    linarith only [h,hbad n,mul_pos (sq_pos_of_pos (hρ n)) hz]
  have hρ_lim : Tendsto ρ atTop (𝓝 0) := by
    refine squeeze_zero (fun n => (hρ n).le)
      (fun n => sqdist_near (hd n).le (hdist n).le (hmin n)) ?_
    simpa [d] using (tendsto_const_nhds (x:= (3:ℝ))).mul
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hc : IsCompact (Metric.sphere (0 : Points 7) 1) := isCompact_sphere _ _
  obtain ⟨w,hw,φ,hφ,hwlim⟩ := hc.tendsto_subseq (x:=v) (fun n => by simp [hunit n])
  have hr0 := hρ_lim.comp hφ.tendsto_atTop
  have ht := hr0.prodMk_nhds hwlim
  have hW : w ∈ sliceUnit := by
    refine ⟨⟨?_,?_⟩,by simpa using hw⟩
    · intro i
      have hh (n : ℕ) : 2*⟪bipyramid i, v n i⟫ + ρ n*‖v n i‖^2 = 0 := by
        have h := radial_unit (v:=v n) (ρ n) hB.2 (by rw [←hZv]; exact (hZc n).2) i
        have hF : ρ n * (2*⟪bipyramid i,v n i⟫+ρ n*‖v n i‖^2) = 0 := by
          nlinarith only [h]
        exact (mul_eq_zero.mp hF).resolve_left (hρ n).ne'
      have hcont : Continuous (fun p : ℝ × Points 7 =>
          2*⟪bipyramid i,p.2 i⟫ + p.1*‖p.2 i‖^2) := by fun_prop
      have hlim := hcont.continuousAt.tendsto.comp ht
      have heq : (fun n => 2*⟪bipyramid i,v (φ n) i⟫+ρ (φ n)*‖v (φ n) i‖^2) =
          fun _ : ℕ => 0 := funext fun n => hh (φ n)
      change Tendsto (fun n => 2*⟪bipyramid i,v (φ n) i⟫+ρ (φ n)*‖v (φ n) i‖^2)
        atTop (𝓝 (2*⟪bipyramid i,w i⟫+0*‖w i‖^2)) at hlim
      rw [heq] at hlim
      have hz := tendsto_nhds_unique hlim tendsto_const_nhds
      linarith
    · intro a ha
      let T (u : Points 7) : ℝ := ∑ i, ⟪u i,a i⟫
      have hh (n : ℕ) : T (v n) = 0 := by
        dsimp [T,v]
        have hz : (∑ i, ⟪Z n i-bipyramid i,a i⟫) = 0 := hortho n a ha
        simp only [real_inner_smul_left,← Finset.mul_sum,hz,mul_zero]
      have hc : Continuous T := by unfold T; fun_prop
      have hl : Tendsto (fun n => T (v (φ n))) atTop (𝓝 (T w)) :=
        hc.continuousAt.tendsto.comp hwlim
      rw [show (fun n => T (v (φ n))) = fun _ : ℕ => 0 from funext (fun n => hh (φ n))] at hl
      exact tendsto_nhds_unique hl tendsto_const_nhds
  have hQl := (Qenergy_cont hf hB w).tendsto.comp ht
  have hnpos : Qenergy f bipyramid (0,w) ≤ 0 := le_of_tendsto' hQl (fun n => he (φ n))
  rw [Qenergy_zero] at hnpos
  exact hnpos.not_gt (hP w hW)

end Sphere.Proofs.M616Aux


namespace Sphere.Proofs.M616Aux
open Sphere.Tasks

lemma energy_pert (η : ℝ) (X : Points 7) :
    Energy (dot (pert η)) X = Energy (dot invOne) X + η*Energy (dot (expPot 2)) X := by
  simp [Energy,dot,pert,Finset.mul_sum,Finset.sum_add_distrib]

lemma exp_energy_nonneg (X : Points 7) : 0 ≤ Energy (dot (expPot 2)) X := by
  simp only [Energy,dot,expPot]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le

lemma stable_side (h06 : M606) (h10 : M610) :
    ∃ δ > 0, ∀ η ∈ Set.Ioo (0:ℝ) δ, UniqueMin (pert η) bipyramid ∧
      Nondegenerate (pert η) bipyramid := by
  have hC := h06.2.1.1
  obtain ⟨e,he,hvar⟩ := var_uniform hC h10 (fun _ => inv_psd h06.2.1)
  let η₀ := e/2
  have hη₀ : η₀ ∈ Set.Ioo (0:ℝ) e := ⟨half_pos he,half_lt_self he⟩
  have hS (η : ℝ) (hη : 0 ≤ η) := (h10.1 _ (pert_spec hη)).1
  obtain ⟨r,hr,hl⟩ := config_local_strict (pert_smooth η₀) hC
    (hS η₀ hη₀.1.le) (hvar η₀ hη₀)
  obtain ⟨ε,hε,hgap⟩ := outer_gap h06.2 r hr
  let G := Energy (dot (expPot 2)) bipyramid + 1
  have hG : 0 < G := by dsimp [G]; linarith [exp_energy_nonneg bipyramid]
  let δ := min η₀ (ε/G)
  have hδ := lt_min hη₀.1 (div_pos hε hG)
  refine ⟨δ,hδ,?_⟩
  intro η hη
  have hη0 : η < η₀ := hη.2.trans_le (min_le_left _ _)
  have hηG : η*G < ε := (lt_div_iff₀ hG).mp (hη.2.trans_le (min_le_right _ _))
  have hηe : η ∈ Set.Ioo (0:ℝ) e := ⟨hη.1,hη0.trans hη₀.2⟩
  have hlt (Y : Points 7) (hY : Configuration Y) (hNY : shape Y ≠ shape bipyramid) :
      Energy (dot (pert η)) bipyramid < Energy (dot (pert η)) Y := by
    by_cases h : dist (shape Y) (shape bipyramid) < r
    · have ha := h06.2.1.2 Y hY
      have hb := hl Y hY h hNY
      rw [energy_pert,energy_pert] at hb ⊢
      let E₀ := Energy (dot invOne) Y - Energy (dot invOne) bipyramid
      let E₁ := Energy (dot (expPot 2)) Y - Energy (dot (expPot 2)) bipyramid
      have hE₀ : 0 ≤ E₀ := sub_nonneg.mpr ha
      have h₀ : 0 < E₀ + η₀*E₁ := by dsimp [E₀,E₁]; linarith only [hb]
      have hmix : 0 < (η₀-η)*E₀ + η*(E₀+η₀*E₁) :=
        add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hη0.le) hE₀)
          (mul_pos hη.1 h₀)
      have heq : η₀*(E₀+η*E₁) = (η₀-η)*E₀+η*(E₀+η₀*E₁) := by ring
      have hp : 0 < η₀*(E₀+η*E₁) := heq.symm ▸ hmix
      have hd : 0 < E₀+η*E₁ := pos_of_mul_pos_right hp hη₀.1.le
      dsimp [E₀,E₁] at hd
      linarith only [hd]
    · have hg := hgap Y hY (le_of_not_gt h)
      rw [energy_pert,energy_pert]
      dsimp [G] at hηG
      have hYY := mul_nonneg hη.1.le (exp_energy_nonneg Y)
      linarith only [hg,hηG,hη.1,hYY]
  refine ⟨⟨⟨hC,?_⟩,?_⟩,positive_nondeg (hS η hη.1.le) hC.2 (hvar η hηe)⟩
  · intro Y hY
    by_cases hy : shape Y = shape bipyramid
    · exact (same_energy _ hy).symm.le
    · exact (hlt Y hY hy).le
  · intro Y hY
    by_contra hp
    exact (not_lt_of_ge (hY.2 _ hC)) (hlt Y hY.1 hp)

end Sphere.Proofs.M616Aux

namespace Sphere.Proofs
open Sphere.Tasks

theorem verifiedM616 (hM606 : M606) (hM610 : M610) (_hM612 : M612) (_hM613 : M613) : M616 := by
  have h := M616Aux.signs
  obtain ⟨δ,hδ,hs⟩ := M616Aux.stable_side hM606 hM610
  exact ⟨h.1,h.2.1,h.2.2,δ,hδ,fun η hη hlt => hs η ⟨hη,hlt⟩⟩

end Sphere.Proofs
