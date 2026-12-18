import SphereWork.M564.Uniform
import SphereWork.M564.Lift

noncomputable section
namespace Sphere.Proofs.M564Work
open Sphere.Tasks Filter Metric Set
open scoped RealInnerProductSpace BigOperators Topology NNReal

open MeasureTheory


def localConclusion (s : ℝ) (μ : Measure ℝ) :=
  ∀ v : V, ‖v‖ < s → Minimum (dot (Laplace μ)) (sliceMap B v) →
    Nondegenerate (Laplace μ) (sliceMap B v) ∧
    ∀ w : V, ‖w‖ < s → Minimum (dot (Laplace μ)) (sliceMap B w) → w = v

theorem local_minima (C : Coords) (h332 : M332) (h422 : M422) (h201 : M201)
    (h561 : M561) (h514 : M514) :
    ∃ r s : ℝ, 0 < r ∧ 0 < s ∧ ∀ μ, smallMeasure μ r → localConclusion s μ := by
  obtain ⟨r,hr,unif⟩ := C.uniform h332 h422 h201 h561 h514
  have t : Tendsto (param C.L) (𝓝 0) (𝓝 0) := by
    simpa only [C.origin] using (param_reg C.L).continuous.tendsto 0
  have small : ∀ᶠ x in 𝓝 (0:Z), ‖x‖ < r :=
    (continuous_norm.tendsto 0).eventually (gt_mem_nhds (by simpa using hr))
  have near := C.left.and (t.eventually (small.and (C.at_min.and (C.lift_hessian h201))))
  obtain ⟨s,hs,good⟩ := Metric.eventually_nhds_iff.mp near
  refine ⟨r,s,hr,hs,fun μ h => ?_⟩
  have a := (h561.1 μ _ hr h 4).1
  have pull (v : V) (sv : ‖v‖ < s) (m : Minimum (dot (Laplace μ)) (sliceMap B v)) :
      C.J (param C.L v) = v ∧ ‖param C.L v‖ < r ∧
      fderiv ℝ (C.F μ) (param C.L v) = 0 ∧
      ((∀ u, u ≠ 0 → 0 < hessAt (C.F μ) (param C.L v) u) →
        Nondegenerate (Laplace μ) (sliceMap B v)) := by
    obtain ⟨e,p,d,l⟩ := good (y := v) (by rwa [dist_zero_right])
    have eq : C.pts (param C.L v) = sliceMap B v := by rw [Coords.pts,e]
    have m' : Minimum (dot (Laplace μ)) (C.pts (param C.L v)) := eq ▸ m
    refine ⟨e,p,d μ a m',?_⟩
    rw [← eq]
    exact l μ h.1 a m'
  intro v sv mv
  obtain ⟨ev,pv,dv,l⟩ := pull v sv mv
  refine ⟨l (unif μ h _ _ pv pv dv dv).2,fun w sw mw => ?_⟩
  obtain ⟨ew,pw,dw,_⟩ := pull w sw mw
  exact ew.symm.trans ((congrArg C.J (unif μ h _ _ pw pv dw dv).1).trans ev)

end Sphere.Proofs.M564Work
