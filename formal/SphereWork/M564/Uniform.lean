import SphereWork.M564.Batch

noncomputable section
namespace Sphere.Proofs.M564Work
open Sphere.Tasks Filter Metric Set
open scoped RealInnerProductSpace BigOperators Topology NNReal

open MeasureTheory


namespace Coords

variable (C : Coords) (h332 : M332) (h422 : M422) (h201 : M201) (h561 : M561)
include h332 h422 h201 h561

lemma regular_family (S : Batch) :
    momentReg (fun j => D (S.μ j)) (fun j => lower (S.μ j)) C.T
      (fun j => C.rest (S.μ j)) C.P := by
  refine ⟨S.lower_top h561,S.growth h561,C.T_reg,C.pure_T h332 h422,C.independent,
    C.P_reg,C.P_flat h332 h422,C.P_pos h332 h422,?_,S.limits h561 C h201⟩
  obtain ⟨r,hr,h⟩ := Metric.eventually_nhds_iff.mp (C.rest_near h201)
  refine ⟨r,hr,fun j z hz => ?_⟩
  exact (h hz _ (S.sm j).1).contDiffWithinAt

/-- The neighbourhood is chosen independently of the distribution and
its mass. Apply the sequential criterion only to stationary points. -/
theorem uniform (h514 : M514) :
    ∃ r : ℝ, 0 < r ∧ ∀ μ, smallMeasure μ r →
      ∀ x y : Z, ‖x‖ < r → ‖y‖ < r →
        fderiv ℝ (C.F μ) x = 0 → fderiv ℝ (C.F μ) y = 0 →
        x = y ∧ ∀ a, a ≠ 0 → 0 < hessAt (C.F μ) x a := by
  by_contra h
  push Not at h
  have a : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r ∧ r ≤ 1 :=
    by
      have p : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r := self_mem_nhdsWithin
      have u : ∀ᶠ r in 𝓝 (0:ℝ), r < 1 := gt_mem_nhds zero_lt_one
      filter_upwards [p,u.filter_mono nhdsWithin_le_nhds] with r hr hu using ⟨hr,hu.le⟩
  obtain ⟨ε,t,he⟩ := exists_seq_forall_of_frequently a.frequently
  have t0 := t.mono_right nhdsWithin_le_nhds
  choose μ sm x y hx hy dx dy bad using fun j => h (ε j) (he j).1
  let S : Batch := ⟨μ,ε,t0,fun j => (he j).1,fun j => (he j).2,sm⟩
  have tx : Tendsto x atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero (fun _ => norm_nonneg _) (fun j => (hx j).le) t0)
  have ty : Tendsto y atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero (fun _ => norm_nonneg _) (fun j => (hy j).le) t0)
  have reg := C.regular_family h332 h422 h201 h561 S
  have e := h514 _ _ _ _ _ _ _ _ _ reg x y tx ty (fun j => ⟨dx j,dy j⟩)
  obtain ⟨j,e,jp⟩ := e.exists
  obtain ⟨a,ne,le⟩ := bad j e
  exact (jp a ne).not_ge le

end Coords

end Sphere.Proofs.M564Work
