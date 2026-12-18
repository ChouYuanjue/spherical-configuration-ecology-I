/- Inverse distance and dimension estimates from Gram.lean and RelativeOpen.lean.
   Adapted from SphereWork/M505/ by @qq290637843 (PR #811),
   153f82e21820a962d031f0a10b03593914427b90, CC BY-NC 4.0. -/
import SphereWork.M506.Gram
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

noncomputable section
open Metric Set MeasureTheory
open scoped NNReal ENNReal

namespace Sphere.Proofs.M506Work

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

variable [NormedSpace ℝ F] [FiniteDimensional ℝ F]

theorem finrank_le_dimension {f : F → Y} {S : Set F} {T : Set Y} {C : ℝ≥0}
    (ho : IsOpen S) (hn : S.Nonempty) (hST : f '' S ⊆ T)
    (h : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ C * dist (f x) (f y)) :
    (Module.finrank ℝ F : ENNReal) ≤ dimH T := by
  have he : dimH S = (Module.finrank ℝ F : ENNReal) :=
    Real.dimH_of_nonempty_interior (by rwa [ho.interior_eq])
  have hi := (inverse_lip f S C h).dimH_image_le
  rw [inverse_image f S (injective_of_lower f S C h), he] at hi
  exact hi.trans (dimH_mono hST)

open Sphere.Tasks Filter
open scoped Topology

omit [FiniteDimensional ℝ F] in
theorem lower {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    {g : F → Z} (hg : ContDiffAt ℝ 2 g 0) (hi : Function.Injective (fderiv ℝ g 0)) :
    ∃ r : ℝ, 0 < r ∧ ∃ C : ℝ≥0, ∀ v ∈ ball (0 : F) r,
      ∀ w ∈ ball (0 : F) r, dist v w ≤ C * dist (g v) (g w) := by
  let D := fderiv ℝ g 0
  obtain ⟨L,hL⟩ := D.toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hi)
  let B := L.toContinuousLinearMap
  let e (v : F) := B (g v) - v
  have hcomp : B.comp D = ContinuousLinearMap.id ℝ F := by
    ext v : 1
    exact DFunLike.congr_fun hL v
  have he : HasStrictFDerivAt e (0 : F →L[ℝ] F) 0 := by
    have h := B.hasStrictFDerivAt.comp 0 (hg.hasStrictFDerivAt
      (hg.differentiableAt (by decide)).hasFDerivAt (by decide))
    have h' : HasStrictFDerivAt (fun v : F => B (g v)) (ContinuousLinearMap.id ℝ F) 0 := by
      rw [hcomp] at h
      exact h
    have j := h'.sub ((ContinuousLinearMap.id ℝ F).hasStrictFDerivAt (x:= (0:F)))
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

theorem exact_dimension {d : ℕ} {g : Vec d → Y} {U : Set (Vec d)} {C K : ℝ≥0}
    (ho : IsOpen U) (hn : U.Nonempty)
    (h : ∀ x ∈ U, ∀ y ∈ U, dist x y ≤ C * dist (g x) (g y))
    (hl : LipschitzOnWith K g U) :
    (∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ x ∈ U, ∀ y ∈ U,
      a * dist x y ≤ dist (g x) (g y) ∧ dist (g x) (g y) ≤ b * dist x y) ∧
    Set.InjOn g U ∧ dimH (g '' U) = d := by
  have pos : 0 < (C:ℝ) + 1 := by positivity
  refine ⟨⟨((C:ℝ)+1)⁻¹,(K:ℝ)+1,inv_pos.mpr pos,by positivity,?_⟩,
    injective_of_lower g U C h,?_⟩
  · intro x hx y hy
    refine ⟨(inv_mul_le_iff₀ pos).mpr ?_,?_⟩
    · exact (h x hx y hy).trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right zero_le_one) dist_nonneg)
    · exact (hl.dist_le_mul x hx y hy).trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right zero_le_one) dist_nonneg)
  have he : dimH U = d := by
    simpa [Vec] using (Real.dimH_of_nonempty_interior
      (show (interior U).Nonempty from by rwa [ho.interior_eq]))
  refine le_antisymm (hl.dimH_image_le.trans_eq he) ?_
  simpa [Vec] using (finrank_le_dimension ho hn Subset.rfl h)

end Sphere.Proofs.M506Work
