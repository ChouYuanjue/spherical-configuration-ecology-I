import SphereWork.M622.Extract
import SphereWork.M622.Phase

/-! # Identity with the phase coefficient of every reduced germ -/

namespace Sphere.Proofs.M622
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section

open Real

private theorem axis_pos (h r : ℝ) :
    pentInvariant (h • r • axis 0) = ((h*r)^2,(1:ℝ)*(h*r)^10) := by
  simp [axis,pentInvariant,tenthHarmonic]

private theorem axis_neg (h r : ℝ) :
    pentInvariant (h • r • axis (π/2)) = ((h*r)^2,(-1:ℝ)*(h*r)^10) := by
  simp [axis,pentInvariant,tenthHarmonic]

private theorem ray_match (hm : M610) {h c : ℝ} (hh : h ≠ 0)
    (hr : chartReady hm (param h c)) {W : Plane → V} {P : Plane → ℝ}
    (hw : reducedPent (tunedPent (h^2)⁻¹ c 0) W P)
    {u : Plane} {a : ℝ} (hu : ∀ r : ℝ, pentInvariant (h • r • u) = ((h*r)^2,a*(h*r)^10)) :
    radial 10 (probe P h) a = h^4 * rayJet hm u (param h c) := by
  have ht : Tendsto (fun r : ℝ => r • u) (𝓝 0) (𝓝 0) := by
    simpa using (show Continuous fun r : ℝ => r • u by fun_prop).tendsto 0
  have he : (fun r => probe P h (a,r)) =ᶠ[𝓝 0]
      fun r => bias h c + h^4 * rayValue hm u (param h c,r) := by
    filter_upwards [ht.eventually (agreement hm hh hr hw)] with r hr
    have hval := hr.2
    rw [hu] at hval
    exact hval
  unfold radial
  rw [he.iteratedDeriv_eq 10,iteratedDeriv_const_add (by decide : 0 < 10),
    iteratedDeriv_const_mul_field]
  rfl

def coefficient (hm : M610) (h c : ℝ) := phase hm (param h c) / h^6

theorem coefficient_eq (hm : M610) {h c : ℝ} (hh : h ≠ 0)
    (hr : chartReady hm (param h c)) {W : Plane → V} {P : Plane → ℝ}
    (hw : reducedPent (tunedPent (h^2)⁻¹ c 0) W P) :
    coefficient hm h c = phaseDer P 1 := by
  have hval := phase_extraction hw.2.2.1 h
  rw [ray_match hm hh hr hw (axis_pos h),ray_match hm hh hr hw (axis_neg h)] at hval
  have hfac : (0:ℝ) < (10:ℕ).factorial := by positivity
  unfold coefficient phase
  field_simp
  apply mul_left_cancel₀ (pow_ne_zero 4 hh)
  linarith only [hval]

end
end Sphere.Proofs.M622
