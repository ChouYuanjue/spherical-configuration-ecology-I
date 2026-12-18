import SphereWork.M574.InputBounds

noncomputable section
open scoped BigOperators RealInnerProductSpace Topology
open Filter Set
namespace Sphere.Work.M574
open Sphere Sphere.Tasks

/-- Unpacking `hM573` together with invariance of `centerCapMin` and the
`hM569` moment bound applied to the representative. -/
theorem eventually_rep_bounds (hM569 : M569) (hM573 : M573) {s : ℝ → ℝ}
    (hs : smallPath s) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      0 < ε ∧ C * Real.sqrt ε < η ∧
      ∀ X : Points 8, centerCapMin (s ε) (1 / 3 - ε) X →
        ∃ Y : Points 8, shape X = shape Y ∧ nearCube Y η ∧
          ‖cubeD Y‖ ≤ C * Real.sqrt ε ∧ ‖cubeA Y‖ ≤ C * ε ∧
          dist Y (parityProjection Y) ≤ C * ε ∧
          centerCapMin (s ε) (1 / 3 - ε) Y ∧
          moment Y 2 ≤ 20 / 3 + boundZ (1 / 3 - ε) + η * ε ^ 3 ∧
          frameError Y ≤ 2 * boundZ (1 / 3 - ε) + 2 * η * ε ^ 3 := by
  obtain ⟨C, hCpos, h573⟩ := hM573 s hs
  have h569 := moment_bound_of_hM569 hM569 hs hη
  -- eventually `C * sqrt ε < η`
  have hsqrt_bound : ∀ᶠ ε in 𝓝[>] (0 : ℝ), C * Real.sqrt ε < η := by
    have hδpos : 0 < (η / C) ^ 2 := by positivity
    have hεsmall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < (η / C) ^ 2 :=
      nhdsWithin_le_nhds (Iio_mem_nhds hδpos)
    filter_upwards [hεsmall, self_mem_nhdsWithin] with ε hε hpos
    have hεpos : 0 < ε := hpos
    have hsq : (C * Real.sqrt ε) ^ 2 < η ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hεpos.le]
      have hC2 : 0 < C ^ 2 := by positivity
      have hmul : C ^ 2 * ε < C ^ 2 * (η / C) ^ 2 :=
        mul_lt_mul_of_pos_left hε hC2
      have heq : C ^ 2 * (η / C) ^ 2 = η ^ 2 := by
        field_simp
      linarith
    have hnonneg : 0 ≤ C * Real.sqrt ε := by positivity
    nlinarith [hη, hnonneg]
  refine ⟨C, hCpos, ?_⟩
  filter_upwards [h573, h569, hsqrt_bound, self_mem_nhdsWithin] with ε hε573 hε569 hsqrt hpos
  refine ⟨hpos, hsqrt, ?_⟩
  intro X hX
  obtain ⟨Y, hshape, hnear, hD, hAy⟩ := hε573 X hX
  have hA : ‖cubeA Y‖ ≤ C * ε := by
    have hdist_nonneg : 0 ≤ dist Y (parityProjection Y) := dist_nonneg
    linarith
  have hdist : dist Y (parityProjection Y) ≤ C * ε := by
    have hnorm_nonneg : 0 ≤ ‖cubeA Y‖ := norm_nonneg _
    linarith
  have hnear_eta : nearCube Y η := ⟨hnear.1, lt_trans hnear.2 hsqrt⟩
  have hYmin : centerCapMin (s ε) (1 / 3 - ε) Y := centerCapMin_copy hX hshape
  have hmom : moment Y 2 ≤ 20 / 3 + boundZ (1 / 3 - ε) + η * ε ^ 3 := by
    have h := hε569 Y hYmin
    simpa using h
  have hfr : frameError Y ≤ 2 * boundZ (1 / 3 - ε) + 2 * η * ε ^ 3 := by
    have hid := moment_two_eq_frameError (centerCapMin_unitPoints hYmin)
    linarith
  exact ⟨Y, hshape, hnear_eta, hD, hA, hdist, hYmin, hmom, hfr⟩

end Sphere.Work.M574
