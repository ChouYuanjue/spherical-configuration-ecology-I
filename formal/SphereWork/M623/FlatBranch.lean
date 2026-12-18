/-
Adapted for M623 by @inertia42 from the author's M622 (PR #852).
Source at 7a5cc2d39c88a6b812c0f5310a567fbaccf1192c, formal/SphereWork/M622/FlatBranch.lean
https://github.com/Phat-137/spherical-configuration-ecology-I/pull/852
CC BY-NC 4.0, see LICENSE and NOTICE.md. The namespace and imports have been relocated.
-/
import SphereWork.M623.Agreement
import SphereWork.M623.Homogeneous

/-!
# Homogeneity of the implicit solution at h = λ = 0

Rescaling a stationary point again gives a stationary point. Uniqueness
then gives a quadratic germ on each ray, for every pair of ring vertices.
-/

namespace Sphere.Proofs.M623
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section

private theorem force_rescale {z : Plane} {v : S} {r : ℝ} (hr : r ≠ 0)
    (hd : DifferentiableAt ℝ scaled ((0,z),v))
    (hd' : DifferentiableAt ℝ scaled ((0,r • z),r^2 • v))
    (hf : force ((0,z),v) = 0) : force ((0,r • z),r^2 • v) = 0 := by
  let T := r^2 • ContinuousLinearMap.id ℝ S
  have hT : ∀ w, T w = r^2 • w := fun _ => rfl
  have h₁ : HasFDerivAt (fun w => scaled ((0,r • z),w))
      (force ((0,r • z),r^2 • v)) (T v) := force_deriv hd'
  have h₂ := h₁.comp v T.hasFDerivAt
  have he : (fun w => scaled ((0,r • z),w)) ∘ T =
      (fun w => r^4 * scaled ((0,z),w)) := funext fun w => scaled_mul r z w
  rw [he] at h₂
  have h₃ := (force_deriv hd).const_smul (r^4)
  rw [hf,smul_zero] at h₃
  have heq := h₂.unique h₃
  apply ContinuousLinearMap.ext
  intro w
  have h := congrArg (fun l : S →L[ℝ] ℝ => l ((r^2)⁻¹ • w)) heq
  change force ((0,r • z),r^2 • v) (T ((r^2)⁻¹ • w)) = 0 at h
  rw [hT,smul_inv_smul₀ (pow_ne_zero 2 hr)] at h
  exact h

theorem graph_limit (hm : M610) :
    Tendsto (fun x : Key => (x,branch hm x)) (𝓝 0) (𝓝 (0:Domain)) := by
  have h := (branch_smooth hm).continuousAt.tendsto
  rw [branch_zero] at h
  exact tendsto_id.prodMk_nhds h

theorem flat_quadratic (hm : M610) (u : Plane) (i j : I) :
    ∃ A : ℝ, ∀ᶠ r in 𝓝 (0 : ℝ),
      second ((0,r • u),branch hm (0,r • u)) i j = A*r^2 := by
  have ht : Tendsto (fun t : ℝ => ((0:Param),t • u)) (𝓝 0) (𝓝 0) := by
    have h := (show Continuous fun t : ℝ => ((0:Param),t • u) by fun_prop).tendsto 0
    rw [zero_smul] at h
    exact h
  have hh := (branch_stationary hm).and ((graph_limit hm).eventually scaled_diff)
  obtain ⟨t,htpos,hstat,hd⟩ := (ht.eventually hh).exists_gt
  let z := t • u
  let v := branch hm (0,z)
  let f := fun r : ℝ => (((0:Param),(r/t) • z),(r/t)^2 • v)
  have hf : Tendsto f (𝓝 0) (𝓝 (0:Domain)) := by
    have h := (show Continuous f by unfold f; fun_prop).tendsto 0
    have h0 : f 0 = 0 := by simp [f]
    rw [h0] at h
    exact h
  refine ⟨second ((0,z),v) i j / t^2,?_⟩
  filter_upwards [hf.eventually (scaled_diff.and (branch_unique hm))] with r hr
  have hzero : force (f r) = 0 := by
    by_cases h : r = 0
    · rw [h,show f 0 = 0 by simp [f]]
      exact (force_regular hm).1
    · exact force_rescale (z := z) (v := v) (r := r/t) (div_ne_zero h htpos.ne')
        hd hr.1 hstat
  have hb : branch hm (0,(r/t) • z) = (r/t)^2 • v := hr.2.mp hzero
  have hu : r • u = (r/t) • z := by
    unfold z
    rw [smul_smul,div_mul_cancel₀ _ htpos.ne']
  rw [hu,hb,second_mul,div_pow]
  ring

end
end Sphere.Proofs.M623
