import SphereTasks.Part8AB
import SphereTasks.Part8E
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.InnerProductSpace.Calculus

open scoped BigOperators RealInnerProductSpace Topology
open Sphere Sphere.Tasks
namespace Sphere.Proofs

private lemma third_derivative_min (f : ℝ → ℝ)
    (hf : ContDiffOn ℝ 3 f (Set.Icc (-1) 1)) :
    ∃ z ∈ Set.Icc (-1:ℝ) 1, ∀ t ∈ Set.Icc (-1:ℝ) 1,
      iteratedDerivWithin 3 f (Set.Icc (-1) 1) z ≤ iteratedDerivWithin 3 f (Set.Icc (-1) 1) t := by
  have hc := hf.continuousOn_iteratedDerivWithin (m := 3) (by norm_num) (uniqueDiffOn_Icc (by norm_num))
  exact isCompact_Icc.exists_isMinOn ⟨0, by norm_num⟩ hc

private lemma cubic_third (x : ℝ) : iteratedDeriv 3 (fun t : ℝ => t^3) x = 6 := by
  rw [iteratedDeriv_pow]
  norm_num [Nat.descFactorial]

private lemma moment_gap_pos (h814 : M814) (v : ℝ) (hv : arcRange v) (hvpos : 0 < v) :
    0 < moment (designArc v) 3 - moment (designArc 0) 3 := by
  have hf : ContDiff ℝ 3 (fun t : ℝ => t^3) := by fun_prop
  exact (h814.2.1 (fun t : ℝ => t^3) hf 6 v (by norm_num)
    (by intro t ht; rw [cubic_third]) hv hvpos).1

private noncomputable def primitive (g : ℝ → ℝ) (c t : ℝ) : ℝ :=
  c + ∫ x in (-1:ℝ)..t, g x

private lemma primitive_deriv (g : ℝ → ℝ) (c : ℝ) (hg : Continuous g) :
    ∀ t, HasDerivAt (primitive g c) (g t) t := by
  intro t
  have hh := intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable (-1) t)
    hg.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
  change HasDerivAt (fun t => c + ∫ x in (-1:ℝ)..t, g x) (g t) t
  exact HasDerivAt.const_add c hh

private lemma primitive_smooth (g : ℝ → ℝ) (c : ℝ) (m : ℕ)
    (hg : ContDiff ℝ m g) : ContDiff ℝ (m+1 : ℕ) (primitive g c) := by
  have hder := primitive_deriv g c hg.continuous
  have hd : Differentiable ℝ (primitive g c) := fun t => (hder t).differentiableAt
  have heq : deriv (primitive g c) = g := funext fun t => (hder t).deriv
  change ContDiff ℝ ((m : WithTop ℕ∞) + 1) (primitive g c)
  apply contDiff_succ_iff_deriv.mpr
  refine ⟨hd, ?_, ?_⟩
  · intro h
    simp at h
  · rw [heq]
    exact hg

private lemma integral_derivWithin_large (g : ℝ → ℝ)
    (hg : ContDiffOn ℝ 1 g (Set.Icc (-1) 1)) (t : ℝ) (ht : t ∈ Set.Icc (-1:ℝ) 1) :
    (∫ x in (-1:ℝ)..t, derivWithin g (Set.Icc (-1) 1) x) = g t - g (-1) := by
  by_cases heq : t = -1
  · subst t; simp
  · have htgt : (-1:ℝ) < t := lt_of_le_of_ne ht.1 (Ne.symm heq)
    have hsub : Set.Icc (-1:ℝ) t ⊆ Set.Icc (-1) 1 := Set.Icc_subset_Icc le_rfl ht.2
    have hc := intervalIntegral.integral_derivWithin_Icc_of_contDiffOn_Icc (hg.mono hsub) (le_of_lt htgt)
    have hchange : (∫ x in (-1:ℝ)..t, derivWithin g (Set.Icc (-1) 1) x) =
        ∫ x in (-1:ℝ)..t, derivWithin g (Set.Icc (-1) t) x := by
      apply intervalIntegral.integral_congr
      rw [Set.uIcc_of_le (le_of_lt htgt)]
      intro x hx
      symm
      apply derivWithin_subset hsub ((uniqueDiffOn_Icc htgt) x hx)
      exact (hg.differentiableOn (by norm_num)) x (hsub hx)
    rw [hchange]
    exact hc

private lemma primitive_eq_on (g h : ℝ → ℝ)
    (hg : ContDiffOn ℝ 1 g (Set.Icc (-1) 1))
    (hh : Set.EqOn h (derivWithin g (Set.Icc (-1) 1)) (Set.Icc (-1) 1)) :
    Set.EqOn (primitive h (g (-1))) g (Set.Icc (-1) 1) := by
  intro t ht
  have hi : (∫ x in (-1:ℝ)..t, h x) = ∫ x in (-1:ℝ)..t, derivWithin g (Set.Icc (-1) 1) x := by
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le ht.1]
    exact hh.mono (Set.Icc_subset_Icc le_rfl ht.2)
  rw [primitive, hi, integral_derivWithin_large g hg t ht]
  ring

private lemma exists_c3_extension (f : ℝ → ℝ)
    (hf : ContDiffOn ℝ 3 f (Set.Icc (-1) 1)) :
    ∃ F : ℝ → ℝ, ContDiff ℝ 3 F ∧ Set.EqOn F f (Set.Icc (-1) 1) := by
  let I := Set.Icc (-1:ℝ) 1
  let f1 := derivWithin f I
  let f2 := derivWithin f1 I
  let f3 := derivWithin f2 I
  have huniq : UniqueDiffOn ℝ I := uniqueDiffOn_Icc (by norm_num)
  have hf1 : ContDiffOn ℝ 2 f1 I := hf.derivWithin huniq (by norm_num)
  have hf2 : ContDiffOn ℝ 1 f2 I := hf1.derivWithin huniq (by norm_num)
  have hf3 : ContinuousOn f3 I := (hf2.derivWithin huniq (m := 0) (by norm_num)).continuousOn
  let clamp : ℝ → ℝ := fun t => max (-1) (min t 1)
  have hclamp : Continuous clamp := continuous_const.max (continuous_id.min continuous_const)
  have hclamp_mem (t : ℝ) : clamp t ∈ I := by
    dsimp [clamp, I]
    constructor
    · exact le_max_left _ _
    · exact max_le (by norm_num) (min_le_right _ _)
  have hclamp_eq (t : ℝ) (ht : t ∈ I) : clamp t = t := by
    dsimp [clamp]
    rw [min_eq_left ht.2, max_eq_right ht.1]
  let g3 := f3 ∘ clamp
  have hg3 : Continuous g3 := hf3.comp_continuous hclamp hclamp_mem
  have hg3eq : Set.EqOn g3 f3 I := by
    intro t ht
    simp [g3, hclamp_eq t ht]
  let g2 := primitive g3 (f2 (-1))
  let g1 := primitive g2 (f1 (-1))
  let g0 := primitive g1 (f (-1))
  have hg2eq : Set.EqOn g2 f2 I := primitive_eq_on f2 g3 hf2 hg3eq
  have hg1eq : Set.EqOn g1 f1 I := primitive_eq_on f1 g2 (hf1.of_le (by norm_num)) hg2eq
  have hg0eq : Set.EqOn g0 f I := primitive_eq_on f g1 (hf.of_le (by norm_num)) hg1eq
  have hg2 : ContDiff ℝ 1 g2 := primitive_smooth g3 (f2 (-1)) 0 (contDiff_zero.mpr hg3)
  have hg1 : ContDiff ℝ 2 g1 := primitive_smooth g2 (f1 (-1)) 1 hg2
  have hg0 : ContDiff ℝ 3 g0 := primitive_smooth g1 (f (-1)) 2 hg1
  exact ⟨g0,hg0,hg0eq⟩

private lemma energy_eq_on_interval {n : ℕ} (X : Points n)
    (hX : UnitPoints X) (f F : ℝ → ℝ) (heq : Set.EqOn F f (Set.Icc (-1) 1)) :
    Energy (dot F) X = Energy (dot f) X := by
  unfold Energy dot
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  apply heq
  have hb := abs_real_inner_le_norm (X i) (X j)
  rw [hX i, hX j, one_mul] at hb
  exact abs_le.mp hb

private lemma extension_third (f F : ℝ → ℝ) (hF : ContDiff ℝ 3 F)
    (heq : Set.EqOn F f (Set.Icc (-1) 1)) (t : ℝ) (ht : t ∈ Set.Icc (-1:ℝ) 1) :
    iteratedDeriv 3 F t = iteratedDerivWithin 3 f (Set.Icc (-1) 1) t := by
  rw [← iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by norm_num)) hF.contDiffAt ht]
  exact iteratedDerivWithin_congr heq ht

private lemma energy_gap_bound (h811 : M811) (h814 : M814) (f F : ℝ → ℝ)
    (hF : ContDiff ℝ 3 F) (heq : Set.EqOn F f (Set.Icc (-1) 1))
    (c v : ℝ) (hc : 0 < c)
    (hlow : ∀ t ∈ Set.Icc (-1:ℝ) 1, c ≤ iteratedDerivWithin 3 f (Set.Icc (-1) 1) t)
    (hv : arcRange v) (hvp : 0 < v) :
    0 < c / 6 * (moment (designArc v) 3 - moment (designArc 0) 3) ∧
      c / 6 * (moment (designArc v) 3 - moment (designArc 0) 3) ≤
      Energy (dot f) (designArc v) - Energy (dot f) (designArc 0) := by
  have hlowF : ∀ t ∈ Set.Icc (-1:ℝ) 1, c ≤ iteratedDeriv 3 F t := by
    intro t ht
    rw [extension_third f F hF heq t ht]
    exact hlow t ht
  have hh := h814.2.1 F hF c v hc hlowF hv hvp
  have hzero : arcRange 0 := by
    change (0:ℝ) ∈ Set.Icc 0 (1 / Real.sqrt 3)
    exact ⟨le_rfl, by positivity⟩
  have hvU : UnitPoints (designArc v) := (h811.2.1 v hv).1.2
  have hzU : UnitPoints (designArc 0) := (h811.2.1 0 hzero).1.2
  have he1 := energy_eq_on_interval (designArc v) hvU f F heq
  have he0 := energy_eq_on_interval (designArc 0) hzU f F heq
  refine ⟨mul_pos (div_pos hc (by norm_num)) hh.1, ?_⟩
  simpa [he1, he0] using hh.2

attribute [local fun_prop] Real.contDiff_sin Real.contDiff_cos Real.contDiff_arctan

private lemma pairPoint_reflection_of_zero (x y : ℝ)
    (hz : 1-x^2-y^2 = 0) : pairPoint x y = reflection mirrorNormal (pairPoint x y) := by
  ext i
  fin_cases i <;> simp [pairPoint, reflection, mirrorNormal, xyz, PiLp.inner_apply,
    Fin.sum_univ_three, RCLike.inner_apply, hz]

private lemma designArc_sqrt_nonzero (h811 : M811) (j : Fin 3) :
    1 - ((-1 + Real.sqrt 14 * Real.cos (Real.pi + (j.val : ℝ) * (2*Real.pi/3))) / 6)^2 -
      (Real.sqrt 7 * Real.sin (Real.pi + (j.val : ℝ) * (2*Real.pi/3)) / 3)^2 ≠ 0 := by
  have hz : arcRange 0 := by
    change (0:ℝ) ∈ Set.Icc 0 (1 / Real.sqrt 3)
    exact ⟨le_rfl, by positivity⟩
  have hc := (h811.2.1 0 hz).1.1
  intro h
  fin_cases j
  · have hh := pairPoint_reflection_of_zero _ _ h
    have he : designArc 0 1 = designArc 0 2 := by
      simpa [designArc] using hh
    have := hc he
    norm_num at this
  · have hh := pairPoint_reflection_of_zero _ _ h
    have he : designArc 0 3 = designArc 0 4 := by
      simpa [designArc] using hh
    have := hc he
    norm_num at this
  · have hh := pairPoint_reflection_of_zero _ _ h
    have he : designArc 0 5 = designArc 0 6 := by
      simpa [designArc] using hh
    have := hc he
    norm_num at this

private lemma designArc_smooth_at_zero (h811 : M811) : ContDiffAt ℝ 3 designArc 0 := by
  have h0 := designArc_sqrt_nonzero h811 0
  have h1 := designArc_sqrt_nonzero h811 1
  have h2 := designArc_sqrt_nonzero h811 2
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_ofNat, Nat.cast_zero, zero_mul,
    Nat.cast_one, one_mul, add_zero] at h0 h1 h2
  apply contDiffAt_pi.mpr
  intro i
  apply (contDiffAt_piLp 2).mpr
  intro j
  fin_cases i <;> fin_cases j <;>
    simp [designArc, pairPoint, reflection, mirrorNormal, xyz, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply] <;>
    fun_prop (disch := simp_all)

private lemma arc_energy_smooth_at_zero (h811 : M811) (F : ℝ → ℝ) (hF : ContDiff ℝ 3 F) :
    ContDiffAt ℝ 2 (fun v => Energy (dot F) (designArc v)) 0 := by
  have ha : ContDiffAt ℝ 2 designArc 0 := (designArc_smooth_at_zero h811).of_le (by norm_num)
  have hF' : ContDiff ℝ 2 F := hF.of_le (by norm_num)
  have hterm (i j : Fin 7) : ContDiffAt ℝ 2 (fun v => F ⟪designArc v i, designArc v j⟫) 0 := by
    have hi := (contDiffAt_pi.mp ha i).inner ℝ (contDiffAt_pi.mp ha j)
    exact hF'.contDiffAt.comp 0 hi
  unfold Energy dot
  apply ContDiffAt.sum
  intro i hi
  apply ContDiffAt.sum
  intro j hj
  exact hterm i j

private lemma arcRange_eventually_right : ∀ᶠ v in 𝓝[Set.Ici (0:ℝ)] 0, arcRange v := by
  have hr : 0 < 1 / Real.sqrt 3 := by positivity
  have hnear : ∀ᶠ v : ℝ in 𝓝 0, v < 1 / Real.sqrt 3 := Iio_mem_nhds hr
  filter_upwards [hnear.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with v hv hv0
  exact ⟨hv0, le_of_lt hv⟩

private lemma arc_energy_within_eq (h811 : M811) (f F : ℝ → ℝ)
    (heq : Set.EqOn F f (Set.Icc (-1) 1)) :
    iteratedDerivWithin 2 (fun v => Energy (dot F) (designArc v)) (Set.Ici 0) 0 =
      iteratedDerivWithin 2 (fun v => Energy (dot f) (designArc v)) (Set.Ici 0) 0 := by
  have heq' : ∀ v, arcRange v → Energy (dot F) (designArc v) = Energy (dot f) (designArc v) := by
    intro v hv
    exact energy_eq_on_interval _ (h811.2.1 v hv).1.2 f F heq
  have hevent : (fun v => Energy (dot F) (designArc v)) =ᶠ[𝓝[Set.Ici (0:ℝ)] 0]
      (fun v => Energy (dot f) (designArc v)) := arcRange_eventually_right.mono heq'
  have hzero : arcRange 0 := by
    change (0:ℝ) ∈ Set.Icc 0 (1 / Real.sqrt 3)
    exact ⟨le_rfl, by positivity⟩
  exact hevent.iteratedDerivWithin_eq (heq' 0 hzero)

private lemma arc_energy_curvature (h811 : M811) (h814 : M814) (f F : ℝ → ℝ)
    (hF : ContDiff ℝ 3 F) (heq : Set.EqOn F f (Set.Icc (-1) 1))
    (hpos : ∀ t ∈ Set.Icc (-1:ℝ) 1, 0 < iteratedDerivWithin 3 f (Set.Icc (-1) 1) t) :
    0 < iteratedDerivWithin 2 (fun v => Energy (dot f) (designArc v)) (Set.Ici 0) 0 := by
  have hpF : ∀ t ∈ Set.Icc (-1:ℝ) 1, 0 < iteratedDeriv 3 F t := by
    intro t ht
    rw [extension_third f F hF heq t ht]
    exact hpos t ht
  have hord := h814.2.2 F hF hpF
  have heqD := arc_energy_within_eq h811 f F heq
  have hwithin : iteratedDerivWithin 2 (fun v => Energy (dot F) (designArc v)) (Set.Ici 0) 0 =
      iteratedDeriv 2 (fun v => Energy (dot F) (designArc v)) 0 :=
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici 0)
      (arc_energy_smooth_at_zero h811 F hF) (by simp)
  rw [← heqD, hwithin]
  exact hord

theorem verifiedM830 (hM811 : M811) (hM814 : M814) : M830 := by
  intro f
  dsimp only
  intro hf hpos
  obtain ⟨F,hF,heq⟩ := exists_c3_extension f hf
  obtain ⟨z,hz,hmin⟩ := third_derivative_min f hf
  refine ⟨z,hz,hmin, ?_, ?_, ?_⟩
  · intro v hv hvp
    exact energy_gap_bound hM811 hM814 f F hF heq (iteratedDerivWithin 3 f (Set.Icc (-1) 1) z) v
      (hpos z hz) hmin hv hvp
  · have hf3 : ContDiff ℝ 3 (fun t : ℝ => t^3) := by fun_prop
    have hp3 : ∀ t ∈ Set.Icc (-1:ℝ) 1, 0 < iteratedDerivWithin 3 (fun t : ℝ => t^3) (Set.Icc (-1) 1) t := by
      intro t ht
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by norm_num)) hf3.contDiffAt ht, cubic_third]
      norm_num
    have hc := arc_energy_curvature hM811 hM814 (fun t : ℝ => t^3) (fun t : ℝ => t^3) hf3 (fun _ _ => rfl) hp3
    exact hc
  · exact arc_energy_curvature hM811 hM814 f F hF heq hpos

end Sphere.Proofs
