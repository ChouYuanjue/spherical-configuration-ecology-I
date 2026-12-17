import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

noncomputable section
open Metric Set MeasureTheory
open scoped NNReal ENNReal

namespace Sphere.Proofs.M505Work

variable {F Y : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]

private def choosePreimage (f : F → Y) (S : Set F) (y : Y) : F := by
  classical
  exact if h : y ∈ f '' S then Classical.choose h else 0

private lemma chosen (f : F → Y) (S : Set F) {y : Y} (hy : y ∈ f '' S) :
    choosePreimage f S y ∈ S ∧ f (choosePreimage f S y) = y := by
  simpa only [choosePreimage,dif_pos hy] using Classical.choose_spec hy

private lemma inverse_image (f : F → Y) (S : Set F) (hf : InjOn f S) :
    choosePreimage f S '' (f '' S) = S := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact (chosen f S hy).1
  · intro hx
    have h : f x ∈ f '' S := ⟨x,hx,rfl⟩
    exact ⟨f x,h,hf (chosen f S h).1 hx (chosen f S h).2⟩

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

theorem finrank_le_dimension {f : F → Y} {S : Set F} {T : Set Y} {C : ℝ≥0}
    (ho : IsOpen S) (hn : S.Nonempty) (hST : f '' S ⊆ T)
    (h : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ C * dist (f x) (f y)) :
    (Module.finrank ℝ F : ENNReal) ≤ dimH T := by
  have he : dimH S = (Module.finrank ℝ F : ENNReal) :=
    Real.dimH_of_nonempty_interior (by rwa [ho.interior_eq])
  have hi := (inverse_lip f S C h).dimH_image_le
  rw [inverse_image f S (injective_of_lower f S C h), he] at hi
  exact hi.trans (dimH_mono hST)

private lemma image_open_pos {f : F → Y} {S : Set F} {C : ℝ≥0}
    (ho : IsOpen S) (hn : S.Nonempty)
    (h : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ C * dist (f x) (f y)) :
    (Measure.hausdorffMeasure (Module.finrank ℝ F : ℝ)) (f '' S) ≠ 0 := by
  let d : ℝ := Module.finrank ℝ F
  let μ : Measure F := Measure.hausdorffMeasure d
  have hb := ho.measure_pos μ hn
  have hi := (inverse_lip f S C h).hausdorffMeasure_image_le (d:=d) (by positivity)
  rw [inverse_image f S (injective_of_lower f S C h)] at hi
  intro hz
  change (Measure.hausdorffMeasure d) (f '' S) = 0 at hz
  rw [hz,mul_zero] at hi
  exact (not_le_of_gt hb) hi

/-- Use only the radius actually supplied by the chart uniqueness hypothesis.
The image of its boundary has zero dimensional measure, so a nonempty
open regular-parameter image cannot be trapped on that boundary. -/
theorem relative_open_of_unique_chart {f : F → Y} {S : Set F} {T V : Set Y}
    {r : ℝ} {K C : ℝ≥0}
    (hr : 0 < r) (hcont : Continuous f)
    (hK : LipschitzOnWith K f (closedBall 0 r))
    (hV : IsOpen V) (hS : IsOpen S) (hSn : S.Nonempty)
    (hSr : S ⊆ ball 0 r) (hST : f '' S ⊆ V ∩ T)
    (hback : ∀ y ∈ V ∩ T, ∃! x, x ∈ ball (0 : F) r ∧ f x = y)
    (hCo : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ C * dist (f x) (f y))
    (hTdim : dimH T ≤ (Module.finrank ℝ F : ENNReal)) :
    ∃ U : Set Y, IsOpen U ∧ (U ∩ T).Nonempty ∧
      dimH (U ∩ T) = (Module.finrank ℝ F : ENNReal) ∧ U ∩ T ⊆ f '' S := by
  let d : ℝ := Module.finrank ℝ F
  have hz : (Measure.hausdorffMeasure d) (sphere (0 : F) r) = 0 :=
    Measure.addHaar_sphere_of_ne_zero (Measure.hausdorffMeasure d) 0 hr.ne'
  have hLip := hK.mono (sphere_subset_closedBall : sphere (0 : F) r ⊆ closedBall 0 r)
  have hμ : (Measure.hausdorffMeasure d) (f '' sphere (0 : F) r) = 0 := by
    apply le_antisymm
    · simpa only [hz,mul_zero] using (hLip.hausdorffMeasure_image_le (d:=d) (by positivity))
    · exact bot_le
  have p : ∃ y ∈ f '' S, y ∉ f '' sphere (0 : F) r := by
    by_contra h
    push_neg at h
    have hle := measure_mono (μ:=Measure.hausdorffMeasure d)
      (show f '' S ⊆ f '' sphere (0 : F) r from h)
    rw [hμ] at hle
    exact image_open_pos hS hSn hCo (le_antisymm hle bot_le)
  obtain ⟨y,hy,hyb⟩ := p
  let bad : Set Y := f '' (closedBall 0 r \ S)
  have hbad : IsClosed bad :=
    (((isCompact_closedBall (0 : F) r).diff hS).image hcont).isClosed
  have hnot : y ∉ bad := by
    rintro ⟨v,hv,he⟩
    obtain ⟨x,hx,hex⟩ := hy
    obtain ⟨u,_,uniq⟩ := hback y (hST ⟨x,hx,hex⟩)
    by_cases hvr : v ∈ ball (0 : F) r
    · have hvx := (uniq v ⟨hvr,he⟩).trans (uniq x ⟨hSr hx,hex⟩).symm
      exact hv.2 (hvx ▸ hx)
    · have heq : dist v 0 = r := le_antisymm hv.1 (le_of_not_gt hvr)
      exact hyb ⟨v,heq,he⟩
  let U : Set Y := V \ bad
  have ho : IsOpen U := IsOpen.sdiff hV hbad
  have hy' := hST hy
  have hyU : y ∈ U ∩ T := ⟨⟨hy'.1,hnot⟩,hy'.2⟩
  have hsub : U ∩ T ⊆ f '' S := by
    intro z hz
    obtain ⟨x,hx,_⟩ := hback z ⟨hz.1.1,hz.2⟩
    by_cases hs : x ∈ S
    · exact ⟨x,hs,hx.2⟩
    · exact False.elim (hz.1.2 ⟨x,⟨ball_subset_closedBall hx.1,hs⟩,hx.2⟩)
  let S' : Set F := S ∩ f ⁻¹' U
  have hS' : IsOpen S' := hS.inter (ho.preimage hcont)
  have hn' : S'.Nonempty := by
    obtain ⟨x,hx,rfl⟩ := hy
    exact ⟨x,hx,hyU.1⟩
  have hf' : f '' S' ⊆ U ∩ T := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨hx.2,(hST ⟨x,hx.1,rfl⟩).2⟩
  refine ⟨U,ho,⟨y,hyU⟩,?_,hsub⟩
  apply le_antisymm ((dimH_mono inter_subset_right).trans hTdim)
  exact finrank_le_dimension hS' hn' hf' (fun x hx z hz => hCo x hx.1 z hz.1)

end Sphere.Proofs.M505Work
