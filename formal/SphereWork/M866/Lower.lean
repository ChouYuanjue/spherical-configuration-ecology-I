/- Local lower estimate at an arbitrary centre, from Gram.lean and Dimension.lean.
   Adapted from SphereWork/M506/ by @inertia42 (PR #836),
   ae039b8a5a4fabc004d83bf3fca207febf52f6cb, CC BY-NC 4.0. -/
/- Inverse distance and dimension estimates from Gram.lean and RelativeOpen.lean.
   Adapted from SphereWork/M505/ by @qq290637843 (PR #811),
   153f82e21820a962d031f0a10b03593914427b90, CC BY-NC 4.0. -/
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Abel
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

noncomputable section
open Metric Set MeasureTheory
open scoped NNReal ENNReal

namespace Sphere.Proofs.M866Work

variable {F Y : Type} [NormedAddCommGroup F]

private def choosePreimage (f : F → Y) (S : Set F) (y : Y) : F := by
  classical
  exact if h : y ∈ f '' S then Classical.choose h else 0

private lemma chosen (f : F → Y) (S : Set F) {y : Y} (hy : y ∈ f '' S) :
    choosePreimage f S y ∈ S ∧ f (choosePreimage f S y) = y := by
  simpa only [choosePreimage,dite_eq_left hy] using Classical.choose_spec hy

private lemma inverse_image (f : F → Y) (S : Set F) (hf : InjOn f S) :
    choosePreimage f S '' (f '' S) = S := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact (chosen f S hy).1
  · intro hx
    have h : f x ∈ f '' S := ⟨x,hx,rfl⟩
    exact ⟨f x,h,hf (chosen f S h).1 hx (chosen f S h).2⟩

variable [MetricSpace Y]

private lemma injective_of_lower (f : F → Y) (S : Set F) (C : ℝ≥0)
    (h : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ C * dist (f x) (f y)) :
    InjOn f S := by
  intro x hx y hy he
  have hxy := h x hx y hy
  rw [he,dist_self,mul_zero,dist_le_zero] at hxy
  exact hxy

private lemma inverse_lip (f : F → Y) (S : Set F) (C : ℝ≥0)
    (h : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ C * dist (f x) (f y)) :
    LipschitzOnWith C (choosePreimage f S) (f '' S) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  have a := chosen f S hx
  have b := chosen f S hy
  simpa only [a.2,b.2] using h _ a.1 _ b.1

open Filter
open scoped Topology

theorem dimension_bound {f : F → Y} {s : Set F} {C : ℝ≥0}
    (h : ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ C * dist (f x) (f y)) :
    dimH s ≤ dimH (univ : Set Y) := by
  have a := (inverse_lip f s C h).dimH_image_le
  rw [inverse_image f s (injective_of_lower f s C h)] at a
  exact a.trans (dimH_mono (subset_univ _))

private lemma zero_strict_small_ball {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {x : Z} {e : Z → Z} (he : HasStrictFDerivAt e (0 : Z →L[ℝ] Z) x) :
    ∃ r : ℝ, 0 < r ∧ ∀ v ∈ ball x r, ∀ w ∈ ball x r,
      dist (e v) (e w) ≤ (1/2 : ℝ) * dist v w := by
  have hbound : ∀ᶠ p : Z × Z in 𝓝 (x,x),
      dist (e p.1) (e p.2) ≤ (1/2 : ℝ) * dist p.1 p.2 := by
    have hb := (hasStrictFDerivAt_iff_isLittleO.mp he).bound
      (show (0:ℝ) < 1/2 by norm_num)
    filter_upwards [hb] with p hp
    simpa only [dist_eq_norm,zero_apply,sub_zero] using hp
  obtain ⟨S,hSo,hS0,hProd⟩ := exists_nhds_square hbound
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp (hSo.mem_nhds hS0)
  refine ⟨r,hr,?_⟩
  intro v hv w hw
  exact hProd (show (v,w) ∈ S ×ˢ S from ⟨hsub hv,hsub hw⟩)

variable [NormedSpace ℝ F]

theorem lower {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    {g : F → Z} {x : F} (hg : ContDiffAt ℝ 1 g x) (hi : Function.Injective (fderiv ℝ g x)) :
    ∃ r : ℝ, 0 < r ∧ ∃ C : ℝ≥0, ∀ v ∈ ball x r,
      ∀ w ∈ ball x r, dist v w ≤ C * dist (g v) (g w) := by
  let D := fderiv ℝ g x
  obtain ⟨L,hL⟩ := D.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hi)
  let B := L.toContinuousLinearMap
  let e (v : F) := B (g v) - v
  have hcomp : B.comp D = ContinuousLinearMap.id ℝ F := by
    ext v : 1
    exact DFunLike.congr_fun hL v
  have he : HasStrictFDerivAt e (0 : F →L[ℝ] F) x := by
    have h := B.hasStrictFDerivAt.comp x (hg.hasStrictFDerivAt
      (hg.differentiableAt (by decide)).hasFDerivAt (by decide))
    have h' : HasStrictFDerivAt (fun v : F => B (g v)) (ContinuousLinearMap.id ℝ F) x := by
      rw [hcomp] at h
      exact h
    have j := h'.sub ((ContinuousLinearMap.id ℝ F).hasStrictFDerivAt (x:=x))
    rw [sub_self] at j
    exact j
  obtain ⟨r,hr,hLocal⟩ := zero_strict_small_ball he
  refine ⟨r,hr,2*‖B‖₊,?_⟩
  intro v hv w hw
  have hsmall := hLocal v hv w hw
  have hB := B.le_opNorm (g v-g w)
  have hrel : v-w = (B (g v)-B (g w)) - (e v-e w) := by unfold e; abel
  have hb : ‖B (g v)-B (g w)‖ ≤ ‖B‖ * dist (g v) (g w) := by
    rw [← map_sub,dist_eq_norm]
    exact hB
  have ht : dist v w ≤ ‖B (g v)-B (g w)‖ + dist (e v) (e w) := by
    rw [dist_eq_norm v w,hrel,dist_eq_norm (e v) (e w)]
    exact norm_sub_le _ _
  change dist v w ≤ ((2*‖B‖₊ : ℝ≥0) : ℝ) * dist (g v) (g w)
  norm_num at hsmall ⊢
  linarith

end Sphere.Proofs.M866Work
