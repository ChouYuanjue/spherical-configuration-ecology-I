import SphereWork.M819.Slice
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Comp

noncomputable section
open Filter Metric Set Topology MeasureTheory
open scoped RealInnerProductSpace BigOperators

namespace Sphere.Proofs.M819Work
open Sphere Sphere.Tasks

/-! ## First and second variation along a spherical path -/

private def spV {n : ℕ} (X v : Points n) (i : Fin n) (s : ℝ) : E :=
  (-(‖v i‖) * Real.sin (s * ‖v i‖)) • X i + Real.cos (s * ‖v i‖) • v i

private def spA {n : ℕ} (X v : Points n) (i : Fin n) (s : ℝ) : E :=
  (-(‖v i‖ ^ 2) * Real.cos (s * ‖v i‖)) • X i +
    (-(‖v i‖) * Real.sin (s * ‖v i‖)) • v i

private lemma hasDerivAt_lin_mul (s r : ℝ) :
    HasDerivAt (fun t : ℝ => t * r) r s := by
  simpa using (hasDerivAt_id s).mul_const r

private lemma hasDerivAt_sin_mul (s r : ℝ) :
    HasDerivAt (fun t : ℝ => Real.sin (t * r)) (Real.cos (s * r) * r) s := by
  simpa [Function.comp_def] using
    (Real.hasDerivAt_sin (s * r)).comp s (hasDerivAt_lin_mul s r)

private lemma hasDerivAt_cos_mul (s r : ℝ) :
    HasDerivAt (fun t : ℝ => Real.cos (t * r)) (-(Real.sin (s * r) * r)) s := by
  simpa [Function.comp_def] using
    (Real.hasDerivAt_cos (s * r)).comp s (hasDerivAt_lin_mul s r)

private lemma hasDerivAt_sphericalPath_apply {n : ℕ} (X v : Points n) (i : Fin n) (s : ℝ) :
    HasDerivAt (fun t : ℝ => sphericalPath X v t i) (spV X v i s) s := by
  by_cases hv : v i = 0
  · have hconst : (fun t : ℝ => sphericalPath X v t i) = fun _ => X i := by
      funext t
      simp [sphericalPath, hv]
    have hq : spV X v i s = 0 := by simp [spV, hv]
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
    simp only [spV]
    congr 1
    · congr 1
      ring

private lemma hasDerivAt_spV {n : ℕ} (X v : Points n) (i : Fin n) (s : ℝ) :
    HasDerivAt (spV X v i) (spA X v i s) s := by
  let r := ‖v i‖
  have hsin := hasDerivAt_sin_mul s r
  have hcos := hasDerivAt_cos_mul s r
  have hsc1 : HasDerivAt (fun t : ℝ => -r * Real.sin (t * r))
      ((-r) * (Real.cos (s * r) * r)) s := by
    simpa using hsin.const_mul (-r)
  have hsc2 : HasDerivAt (fun t : ℝ => Real.cos (t * r))
      (-(Real.sin (s * r) * r)) s := hcos
  have hsum := (hsc1.smul_const (X i)).add (hsc2.smul_const (v i))
  have hfun : spV X v i = fun t : ℝ => (-r * Real.sin (t * r)) • X i +
      Real.cos (t * r) • v i := by
    rfl
  rw [hfun]
  convert hsum using 1
  simp only [spA, r]
  congr 1
  · congr 1
    ring
  · congr 1
    ring

private lemma sp_path_zero {n : ℕ} (X v : Points n) (i : Fin n) :
    sphericalPath X v 0 i = X i := by simp [sphericalPath]

private lemma spV_zero {n : ℕ} (X v : Points n) (i : Fin n) : spV X v i 0 = v i := by
  simp [spV]

private lemma spA_zero {n : ℕ} (X v : Points n) (i : Fin n) :
    spA X v i 0 = (-(‖v i‖ ^ 2)) • X i := by simp [spA]

private lemma sphericalPath_norm {n : ℕ} (X v : Points n) (hX : Configuration X)
    (hv : Tangent X v) (i : Fin n) (s : ℝ) :
    ‖sphericalPath X v s i‖ = 1 := by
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

private def spG {n : ℕ} (X v : Points n) (i j : Fin n) (s : ℝ) : ℝ :=
  ⟪sphericalPath X v s i, sphericalPath X v s j⟫

private def spG' {n : ℕ} (X v : Points n) (i j : Fin n) (s : ℝ) : ℝ :=
  ⟪sphericalPath X v s i, spV X v j s⟫ + ⟪spV X v i s, sphericalPath X v s j⟫

private lemma hasDerivAt_spG {n : ℕ} (X v : Points n) (i j : Fin n) (s : ℝ) :
    HasDerivAt (spG X v i j) (spG' X v i j s) s := by
  have h := HasDerivAt.inner ℝ (hasDerivAt_sphericalPath_apply X v i s)
    (hasDerivAt_sphericalPath_apply X v j s)
  change HasDerivAt (fun t : ℝ => ⟪sphericalPath X v t i, sphericalPath X v t j⟫)
    (⟪sphericalPath X v s i, spV X v j s⟫ +
      ⟪spV X v i s, sphericalPath X v s j⟫) s
  convert h using 1

private lemma spG_zero {n : ℕ} (X v : Points n) (i j : Fin n) :
    spG X v i j 0 = ⟪X i, X j⟫ := by simp [spG, sp_path_zero]

private lemma spG'_zero {n : ℕ} (X v : Points n) (i j : Fin n) :
    spG' X v i j 0 = edgeD X v i j := by
  simp [spG', edgeD, sp_path_zero, spV_zero, add_comm]

private lemma hasDerivAt_spG'_zero {n : ℕ} (X v : Points n) (i j : Fin n) :
    HasDerivAt (spG' X v i j)
      (2 * ⟪v i, v j⟫ - ⟪X i, X j⟫ * (‖v i‖ ^ 2 + ‖v j‖ ^ 2)) 0 := by
  have hp_i := hasDerivAt_sphericalPath_apply X v i 0
  have hp_j := hasDerivAt_sphericalPath_apply X v j 0
  have hq_i := hasDerivAt_spV X v i 0
  have hq_j := hasDerivAt_spV X v j 0
  have h1 : HasDerivAt (fun s => ⟪sphericalPath X v s i, spV X v j s⟫)
      (⟪sphericalPath X v 0 i, spA X v j 0⟫ + ⟪spV X v i 0, spV X v j 0⟫) 0 :=
    HasDerivAt.inner ℝ hp_i hq_j
  have h2 : HasDerivAt (fun s => ⟪spV X v i s, sphericalPath X v s j⟫)
      (⟪spV X v i 0, spV X v j 0⟫ + ⟪spA X v i 0, sphericalPath X v 0 j⟫) 0 :=
    HasDerivAt.inner ℝ hq_i hp_j
  have h := h1.add h2
  convert h using 1
  · rfl
  · simp only [sp_path_zero, spV_zero, spA_zero]
    rw [real_inner_smul_right, real_inner_smul_left]
    ring

private lemma hasDerivAt_deriv_spG {n : ℕ} (X v : Points n) (i j : Fin n) :
    HasDerivAt (deriv (spG X v i j))
      (2 * ⟪v i, v j⟫ - ⟪X i, X j⟫ * (‖v i‖ ^ 2 + ‖v j‖ ^ 2)) 0 := by
  have heq : deriv (spG X v i j) = spG' X v i j := by
    funext s
    exact (hasDerivAt_spG X v i j s).deriv
  rw [heq]
  exact hasDerivAt_spG'_zero X v i j

private lemma inner_lt_one_of_config {n : ℕ} (X : Points n) (hX : Configuration X)
    {i j : Fin n} (hij : i < j) : ⟪X i, X j⟫ < 1 := by
  have hne : X i - X j ≠ 0 := by
    intro h
    have heq : X i = X j := sub_eq_zero.mp h
    exact (ne_of_lt hij) (hX.1 heq)
  have hpos : 0 < ‖X i - X j‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
  have hsq := norm_sub_sq_real (X i) (X j)
  rw [hX.2 i, hX.2 j] at hsq
  nlinarith

private lemma eventually_spG_lt_one {n : ℕ} (X v : Points n) (hX : Configuration X)
    {i j : Fin n} (hij : i < j) : ∀ᶠ s in 𝓝 (0 : ℝ), spG X v i j s < 1 := by
  have hcont : ContinuousAt (spG X v i j) 0 := (hasDerivAt_spG X v i j 0).continuousAt
  have hlt : spG X v i j 0 < 1 := by
    simpa [spG_zero] using inner_lt_one_of_config X hX hij
  exact hcont.eventually_lt continuousAt_const hlt

private lemma deriv_of_contDiffOn_two {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Set.Iio 1)) {x : ℝ} (hx : x < 1) :
    HasDerivAt f (deriv f x) x := by
  have hcat : ContDiffAt ℝ 2 f x := hf.contDiffAt (isOpen_Iio.mem_nhds hx)
  exact (hcat.differentiableAt (by norm_num)).hasDerivAt

private lemma deriv_deriv_of_contDiffOn_two {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Set.Iio 1)) {x : ℝ} (hx : x < 1) :
    HasDerivAt (deriv f) ((iteratedDeriv 2 f) x) x := by
  have hcat : ContDiffAt ℝ 2 f x := hf.contDiffAt (isOpen_Iio.mem_nhds hx)
  have hcd1 : ContDiffAt ℝ 1 (deriv f) x := hcat.derivWithin (m := 1) (by norm_num)
  have hdiff : DifferentiableAt ℝ (deriv f) x := hcd1.differentiableAt (by norm_num)
  have h := hdiff.hasDerivAt
  have htwo : iteratedDeriv 2 f = deriv (deriv f) := by
    rw [show (2 : ℕ) = 1 + 1 by norm_num, iteratedDeriv_succ, iteratedDeriv_one]
  simpa [htwo] using h

private lemma hasDerivAt_spEdgeF {f : ℝ → ℝ} {n : ℕ} {X v : Points n}
    (hf : ContDiffOn ℝ 2 f (Set.Iio 1)) (hX : Configuration X)
    {i j : Fin n} (hij : i < j) :
    HasDerivAt (fun s => f (spG X v i j s))
      (deriv f ⟪X i, X j⟫ * edgeD X v i j) 0 := by
  have hlt := inner_lt_one_of_config X hX hij
  have hfd := deriv_of_contDiffOn_two hf hlt
  have hfd' : HasDerivAt f (deriv f ⟪X i, X j⟫) (spG X v i j 0) := by
    simpa [spG_zero] using hfd
  have hg0 := hasDerivAt_spG X v i j 0
  have hcomp := hfd'.comp 0 hg0
  simpa [Function.comp_def, spG'_zero] using hcomp

private lemma hasDerivAt_spEdgeH {f : ℝ → ℝ} {n : ℕ} {X v : Points n}
    (hf : ContDiffOn ℝ 2 f (Set.Iio 1)) (hX : Configuration X)
    {i j : Fin n} (hij : i < j) :
    HasDerivAt (fun s => deriv f (spG X v i j s) * spG' X v i j s)
      (iteratedDeriv 2 f ⟪X i, X j⟫ * (edgeD X v i j) ^ 2 +
       deriv f ⟪X i, X j⟫ *
        (2 * ⟪v i, v j⟫ - ⟪X i, X j⟫ * (‖v i‖ ^ 2 + ‖v j‖ ^ 2))) 0 := by
  have hlt := inner_lt_one_of_config X hX hij
  have hfd := deriv_deriv_of_contDiffOn_two hf hlt
  have hfd' : HasDerivAt (deriv f) ((iteratedDeriv 2 f) ⟪X i, X j⟫)
      (spG X v i j 0) := by
    simpa [spG_zero] using hfd
  have hg0 := hasDerivAt_spG X v i j 0
  have hcomp : HasDerivAt (fun s => deriv f (spG X v i j s))
      ((iteratedDeriv 2 f ⟪X i, X j⟫) * edgeD X v i j) 0 := by
    have h := hfd'.comp 0 hg0
    simpa [Function.comp_def, spG'_zero] using h
  have hprod := hcomp.mul (hasDerivAt_spG'_zero X v i j)
  convert hprod using 1
  simp [spG'_zero, spG_zero]
  ring

private lemma eventually_all_spG_lt_one {n : ℕ} (X v : Points n) (hX : Configuration X) :
    ∀ᶠ s in 𝓝 (0 : ℝ), ∀ i j : Fin n, i < j → spG X v i j s < 1 := by
  rw [Filter.eventually_all]
  intro i
  rw [Filter.eventually_all]
  intro j
  by_cases hij : i < j
  · filter_upwards [eventually_spG_lt_one X v hX hij] with s hs
    intro _
    exact hs
  · exact Filter.Eventually.of_forall (fun s h => absurd h hij)

private lemma eventually_spherical_configuration {n : ℕ} (X v : Points n) (hX : Configuration X)
    (hv : Tangent X v) : ∀ᶠ s in 𝓝 (0 : ℝ), Configuration (sphericalPath X v s) := by
  filter_upwards [eventually_all_spG_lt_one X v hX] with s hs
  refine ⟨?_, fun i => sphericalPath_norm X v hX hv i s⟩
  intro i j hij
  by_contra hne
  have hne' : i ≠ j := hne
  rcases lt_or_gt_of_ne hne' with hlt | hgt
  · have h := hs i j hlt
    have hi : spG X v i j s = 1 := by
      rw [show spG X v i j s = ⟪sphericalPath X v s i, sphericalPath X v s i⟫ by
        simp [spG, hij]]
      rw [real_inner_self_eq_norm_sq, sphericalPath_norm X v hX hv i s]
      norm_num
    linarith
  · have h := hs j i hgt
    have hj : spG X v j i s = 1 := by
      rw [show spG X v j i s = ⟪sphericalPath X v s j, sphericalPath X v s j⟫ by
        simp [spG, hij.symm]]
      rw [real_inner_self_eq_norm_sq, sphericalPath_norm X v hX hv j s]
      norm_num
    linarith

private lemma spEnergy_first {f : ℝ → ℝ} {n : ℕ} {X v : Points n}
    (hf : ContDiffOn ℝ 2 f (Set.Iio 1)) (hX : Configuration X) :
    HasDerivAt (fun s => Energy (dot f) (sphericalPath X v s)) (firstVar f X v) 0 := by
  have hsum : HasDerivAt
      (fun s => ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => i < j),
        f (spG X v i j s))
      (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => i < j),
        deriv f ⟪X i, X j⟫ * edgeD X v i j) 0 := by
    apply HasDerivAt.fun_sum
    intro i _
    apply HasDerivAt.fun_sum
    intro j hj
    exact hasDerivAt_spEdgeF hf hX (Finset.mem_filter.mp hj).2
  simpa [Energy, dot, firstVar, spG] using hsum

private lemma spEnergy_second {f : ℝ → ℝ} {n : ℕ} {X v : Points n}
    (hf : ContDiffOn ℝ 2 f (Set.Iio 1)) (hX : Configuration X) :
    HasDerivAt (deriv (fun s => Energy (dot f) (sphericalPath X v s)))
      (secondVar f X v) 0 := by
  have heq : deriv (fun s => Energy (dot f) (sphericalPath X v s)) =ᶠ[𝓝 (0 : ℝ)]
      fun s => ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => i < j),
        deriv f (spG X v i j s) * spG' X v i j s := by
    filter_upwards [eventually_all_spG_lt_one X v hX] with s hs
    have hderiv : HasDerivAt
        (fun s => ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => i < j),
          f (spG X v i j s))
        (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => i < j),
          deriv f (spG X v i j s) * spG' X v i j s) s := by
      apply HasDerivAt.fun_sum
      intro i _
      apply HasDerivAt.fun_sum
      intro j hj
      have hlt := hs i j (Finset.mem_filter.mp hj).2
      have hcat : ContDiffAt ℝ 2 f (spG X v i j s) :=
        hf.contDiffAt (isOpen_Iio.mem_nhds hlt)
      have hdiff : DifferentiableAt ℝ f (spG X v i j s) :=
        hcat.differentiableAt (by norm_num)
      have hcomp := hdiff.hasDerivAt.comp s (hasDerivAt_spG X v i j s)
      simpa [Function.comp_def] using hcomp
    have hfun : (fun s => Energy (dot f) (sphericalPath X v s)) =
        fun s => ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => i < j),
          f (spG X v i j s) := by
      funext t
      simp [Energy, dot, spG]
    rw [hfun]
    exact hderiv.deriv
  have hsum : HasDerivAt
      (fun s => ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => i < j),
        deriv f (spG X v i j s) * spG' X v i j s)
      (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => i < j),
        (iteratedDeriv 2 f ⟪X i, X j⟫ * (edgeD X v i j) ^ 2 +
         deriv f ⟪X i, X j⟫ *
          (2 * ⟪v i, v j⟫ - ⟪X i, X j⟫ * (‖v i‖ ^ 2 + ‖v j‖ ^ 2)))) 0 := by
    apply HasDerivAt.fun_sum
    intro i _
    apply HasDerivAt.fun_sum
    intro j hj
    exact hasDerivAt_spEdgeH hf hX (Finset.mem_filter.mp hj).2
  have hres := hsum.congr_of_eventuallyEq heq
  simpa [secondVar] using hres

/-- The second derivative along a spherical path is `secondVar`. -/
lemma iteratedDeriv_two_spherical_energy {f : ℝ → ℝ} {n : ℕ} {X v : Points n}
    (hf : ContDiffOn ℝ 2 f (Set.Iio 1)) (hX : Configuration X) :
    iteratedDeriv 2 (fun s => Energy (dot f) (sphericalPath X v s)) 0 = secondVar f X v := by
  have h := spEnergy_second (v := v) hf hX
  have h2 : iteratedDeriv 2 (fun s => Energy (dot f) (sphericalPath X v s)) 0 =
      deriv (deriv (fun s => Energy (dot f) (sphericalPath X v s))) 0 := by
    rw [show (2 : ℕ) = 1 + 1 by norm_num, iteratedDeriv_succ, iteratedDeriv_one]
  rw [h2, h.deriv]

/-- `onSlice` scales linearly to the spherical path. -/
lemma point_smul_eq_sphericalPath_coord (x v : E) (s : ℝ) :
    point x (s • v) =
      Real.cos (s * ‖v‖) • x + (Real.sin (s * ‖v‖) / ‖v‖) • v := by
  by_cases hv : v = 0
  · subst hv
    simp [point]
  have hr : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  by_cases hs : s = 0
  · subst hs
    simp [point]
  have hsr : s * ‖v‖ ≠ 0 := mul_ne_zero hs hr
  have hnorm : ‖s • v‖ = |s| * ‖v‖ := by
    rw [norm_smul, Real.norm_eq_abs]
  rw [point, hnorm]
  have hcos : Real.cos (|s| * ‖v‖) = Real.cos (s * ‖v‖) := by
    rcases le_total 0 s with hs0 | hs0
    · rw [abs_of_nonneg hs0]
    · rw [abs_of_nonpos hs0]
      rw [show -s * ‖v‖ = -(s * ‖v‖) by ring, Real.cos_neg]
  have hsin : (Real.sin (|s| * ‖v‖) / (|s| * ‖v‖)) • (s • v) =
      (Real.sin (s * ‖v‖) / ‖v‖) • v := by
    rw [smul_smul]
    congr 1
    rcases lt_trichotomy s 0 with hsneg | rfl | hspos
    · rw [abs_of_neg hsneg]
      have hsinneg : Real.sin ((-s) * ‖v‖) = - Real.sin (s * ‖v‖) := by
        rw [show (-s) * ‖v‖ = -(s * ‖v‖) by ring, Real.sin_neg]
      rw [hsinneg]
      field_simp [hsneg.ne, hr]
    · simp
    · rw [abs_of_pos hspos]
      field_simp [hspos.ne', hr]
  rw [hcos, hsin]

lemma sliceMap_line_eq_sphericalPath {q : ℝ} (L : Vec 13 →ₗ[ℝ] Points 8)
    (w : Vec 13) (s : ℝ) :
    sliceMap q L (s • w) = sphericalPath (antiprism q) (L w) s := by
  funext i
  rw [sliceMap, onSlice_eq_point, map_smul]
  change point (antiprism q i) (s • (L w i)) = sphericalPath (antiprism q) (L w) s i
  rw [point_smul_eq_sphericalPath_coord]
  rfl

/-! ## Smoothness of the slice energy -/

/-- Energy of the slice at height parameter `p`. -/
def sliceEnergy (q : ℝ) (L : Vec 13 →ₗ[ℝ] Points 8) (g : ℝ → ℝ) (p : Vec 13) : ℝ :=
  Energy (dot g) (sliceMap q L p)

lemma sliceEnergy_contDiff {q : ℝ} (L : Vec 13 →ₗ[ℝ] Points 8) (hq0 : 0 < q) (hq1 : q < 1)
    (hL : ∀ p, normalSlice (antiprism q) (L p)) {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) :
    ContDiff ℝ 2 (sliceEnergy q L g) := by
  have hS := slice_contDiff q L hq0 hq1 hL
  have hcoord : ∀ i : Fin 8, ContDiff ℝ 2 (fun p => sliceMap q L p i) := by
    intro i
    exact (contDiff_pi.mp hS) i
  have hterm : ∀ i j : Fin 8,
      ContDiff ℝ 2 (fun p => g ⟪sliceMap q L p i, sliceMap q L p j⟫) := by
    intro i j
    exact hg.comp ((hcoord i).inner ℝ (hcoord j))
  have hEnergy : ContDiff ℝ 2 (fun p =>
      ∑ i : Fin 8, ∑ j ∈ Finset.univ.filter (fun j => i < j),
        g ⟪sliceMap q L p i, sliceMap q L p j⟫) := by
    apply ContDiff.sum
    intro i _
    apply ContDiff.sum
    intro j _
    exact hterm i j
  unfold sliceEnergy
  simpa [Energy, dot] using hEnergy

/-- The iterated second Fréchet derivative applied to a diagonal vector is the
second derivative along the corresponding line. -/
lemma iteratedFDeriv_two_diag_eq_iteratedDeriv {Φ : Vec 13 → ℝ}
    (hΦ : ContDiff ℝ 2 Φ) (p w : Vec 13) :
    (iteratedFDeriv ℝ 2 Φ p : (Fin 2 → Vec 13) → ℝ) (fun _ => w) =
      iteratedDeriv 2 (fun u : ℝ => Φ (p + u • w)) 0 := by
  let line : ℝ → Vec 13 := fun u => p + u • w
  have hline : ContDiffAt ℝ 2 line 0 := by fun_prop
  have hval := iteratedDeriv_vcomp_two (g := Φ) (f := line) (x := 0)
    (hΦ.contDiffAt) hline
  have hf0 : line 0 = p := by simp [line]
  have hderiv : deriv line 0 = w := by
    have h := ((hasDerivAt_id (0:ℝ)).smul_const w).const_add p
    simpa [line] using h.deriv
  have hline_deriv : deriv line = fun _ => w := by
    funext u
    have h := ((hasDerivAt_id u).smul_const w).const_add p
    simpa [line] using h.deriv
  have hsecond : iteratedDeriv 2 line 0 = 0 := by
    rw [show (2 : ℕ) = 1 + 1 by norm_num, iteratedDeriv_succ, iteratedDeriv_one,
      hline_deriv]
    simp
  rw [hf0, hderiv, hsecond] at hval
  simp only [ContinuousLinearMap.map_zero, add_zero] at hval
  simpa [Function.comp_def, line] using hval.symm

end Sphere.Proofs.M819Work
