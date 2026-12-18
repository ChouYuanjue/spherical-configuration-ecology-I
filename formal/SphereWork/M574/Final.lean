import SphereWork.M574.SequenceExtraction
import SphereWork.M574.ProjectionBlock

noncomputable section
open scoped BigOperators RealInnerProductSpace Topology
open Filter Set
namespace Sphere.Work.M574

open Sphere Sphere.Tasks
open Sphere.Work.M574.M2

/-- The parity projection has cap `1/3 - ε + K1 ε^2` for near-cube feasible points. -/
lemma maxLe_parityProjection_eventually {C : ℝ} (hC : 0 < C) :
    ∃ K1 : ℝ, 0 ≤ K1 ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε →
      ∀ Y : Points 8, UnitPoints Y → MaxLe Y (1 / 3 - ε) →
        nearCube Y (C * Real.sqrt ε) →
        ‖cubeA Y‖ + dist Y (parityProjection Y) ≤ C * ε →
        dist (parityProjection Y) cubeRep ≤ 1 / 10 →
        MaxLe (parityProjection Y) (1 / 3 - ε + K1 * ε ^ 2) := by
  refine ⟨800 * C ^ 2, by positivity, ?_⟩
  have hsqrt : Tendsto (fun ε : ℝ => Real.sqrt ε) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h := (Real.continuous_sqrt.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simpa [Function.comp_def] using h
  have hCroot : Tendsto (fun ε : ℝ => C * Real.sqrt ε) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using hsqrt.const_mul C
  have hroot10 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), C * Real.sqrt ε ≤ 1 / 10 := by
    have h := hCroot.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 10)
    filter_upwards [h] with ε hε
    exact le_of_lt hε
  have hε13 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ≤ 1 / 3 := by
    have h : Tendsto (fun ε : ℝ => ε) (𝓝[>] (0 : ℝ)) (𝓝 0) := nhdsWithin_le_nhds
    have h' := h.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 3))
    filter_upwards [h'] with ε hε
    exact le_of_lt hε
  filter_upwards [self_mem_nhdsWithin, hroot10, hε13] with ε hεmem hroot hε3
  intro hεpos Y hunit hmax hnear hbound hdistP
  have hrpos : 0 < C * Real.sqrt ε :=
    mul_pos hC (Real.sqrt_pos.mpr hεpos)
  have hr' : C * Real.sqrt ε ≤ 1 / 10 := hroot
  have hq0 : 0 ≤ 1 / 3 - ε := by linarith
  have hblock := parityProjection_blockDomain Y hunit hrpos hr' hnear.2 hmax hq0 hdistP
  have hS : parityOffsetSq Y ≤ 8 * (C * ε) ^ 2 := by
    have h1 := parityOffsetSq_le_dist Y
    have h2 : dist Y (parityProjection Y) ≤ C * ε := by
      have hd := dist_nonneg (x := Y) (y := parityProjection Y)
      have ha := norm_nonneg (cubeA Y)
      linarith
    have h3 : dist Y (parityProjection Y) ^ 2 ≤ (C * ε) ^ 2 :=
      pow_le_pow_left₀ dist_nonneg h2 2
    nlinarith [h1, h3]
  intro i j hij
  have hle : ⟪parityProjection Y i, parityProjection Y j⟫ ≤
      1 / 3 - ε + 100 * parityOffsetSq Y := hblock.2.2.1 i j hij
  have h100 : 100 * parityOffsetSq Y ≤ 800 * C ^ 2 * ε ^ 2 := by
    have hC2 : 0 ≤ C ^ 2 := sq_nonneg C
    nlinarith [hS, hεpos, sq_nonneg (C * ε)]
  linarith

/-- Assembly of `M574` from its four inputs. -/
theorem verifiedM574_aux (hM356 : M356) (hM569 : M569) (hM572 : M572) (hM573 : M573) :
    M574 := by
  intro s hs η hη
  obtain ⟨C0, hC0pos, h573⟩ := hM573 s hs
  obtain ⟨K1, hK1, hMax⟩ := maxLe_parityProjection_eventually hC0pos
  obtain ⟨K3, hK3, hSecond⟩ :=
    M2.second_order_bounds_of_M356 hM356 hM569 hs hC0pos hK1 hMax
  have hOff := eventually_offset_lt hM572 hs hC0pos hK3 hSecond
  have hSecondη := hSecond η hη
  have hOffη := hOff η hη
  have hsqrt : Tendsto (fun ε : ℝ => Real.sqrt ε) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h := (Real.continuous_sqrt.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simpa [Function.comp_def] using h
  have hCroot : Tendsto (fun ε : ℝ => C0 * Real.sqrt ε) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using hsqrt.const_mul C0
  have hCη : ∀ᶠ ε in 𝓝[>] (0 : ℝ), C0 * Real.sqrt ε < η :=
    hCroot.eventually (Iio_mem_nhds hη)
  filter_upwards [h573, hSecondη, hOffη, hCη, self_mem_nhdsWithin] with
    ε h573ε hBε hOε hCηε hεmem
  intro X hX
  obtain ⟨Y, hshape, hnear, hD, hA⟩ := h573ε X hX
  refine ⟨Y, hshape, ?_, ?_, ?_⟩
  · exact ⟨hnear.1, lt_trans hnear.2 hCηε⟩
  · exact hOε hεmem X Y hX hshape hnear hD hA
  · exact (hBε hεmem X Y hX hshape hnear hA).1

end Sphere.Work.M574
