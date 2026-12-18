import SphereWork.M623.Identification
import SphereWork.M623.Radial
import SphereWork.M623.MixedExtraction
import SphereWork.M623.Omega

/-!
# Identifying the three rescaled entries of the reduced Hessian

The rays have phase multipliers +1, −1 and 0. The second difference in
that order recovers the full phase Hessian, four times the coefficient
of the highest cosine in degree twenty.
-/

namespace Sphere.Proofs.M623
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section


open Real

private theorem polar_identity (h r φ : ℝ) :
    pentInvariant (h • r • axis φ) = ((h*r)^2,cos (10*φ)*(h*r)^10) := by
  unfold axis pentInvariant tenthHarmonic
  simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul,mul_pow]
  apply Prod.ext
  · simp only
    linear_combination h^2*r^2*cos_sq_add_sin_sq φ
  · simp only
    rw [show 10*φ = 5*(2*φ) by ring,cos_five,cos_two_mul,
      show sin φ^10 = (sin φ^2)^5 by ring,show sin φ^8 = (sin φ^2)^4 by ring,
      show sin φ^6 = (sin φ^2)^3 by ring,show sin φ^4 = (sin φ^2)^2 by ring,
      sin_sq]
    ring

theorem axis_mid (h r : ℝ) :
    pentInvariant (h • r • axis (π/20)) = ((h*r)^2,(0:ℝ)*(h*r)^10) := by
  rw [polar_identity,mid_phase]

def pure (hm : M610) (p : Param) :=
  2 * axisJet hm (π/20) 4 p / ((4:ℕ).factorial : ℝ)

def cross (hm : M610) (p : Param) :=
  (axisJet hm 0 12 p - axisJet hm (π/2) 12 p) / (2*(12:ℕ).factorial : ℝ)

theorem pure_smooth (hm : M610) : ContDiffAt ℝ ∞ (pure hm) 0 := by
  unfold pure
  simp only [div_eq_mul_inv]
  exact (contDiffAt_const.mul (axisJet_smooth hm _ _)).mul contDiffAt_const

theorem cross_smooth (hm : M610) : ContDiffAt ℝ ∞ (cross hm) 0 := by
  unfold cross
  simp only [div_eq_mul_inv]
  exact ((axisJet_smooth hm _ _).sub (axisJet_smooth hm _ _)).mul contDiffAt_const

variable (hm : M610) {h c : ℝ} (hh : h ≠ 0) (hr : chartReady hm (param h c))
  {W : Plane → V} {P : Plane → ℝ} (hw : reducedPent (tunedPent (h^2)⁻¹ c 0) W P)

include hh hr hw in
theorem pure_eq : pure hm (param h c) = radialDer P 2 := by
  have he := radial_extraction hw.2.2.1 h
  rw [ray_match hm (by decide : 0 < 4) hh hr hw (axis_mid h)] at he
  unfold pure axisJet
  field_simp
  apply mul_left_cancel₀ (pow_ne_zero 4 hh)
  linarith only [he]

include hh hr hw in
theorem cross_eq : cross hm (param h c) = h^8 * mixedPent P := by
  have he := mixed_extraction hw.2.2.1 h
  rw [ray_match hm (by decide : 0 < 12) hh hr hw (axis_pos h),
    ray_match hm (by decide : 0 < 12) hh hr hw (axis_neg h)] at he
  unfold cross axisJet
  field_simp
  apply mul_left_cancel₀ (pow_ne_zero 4 hh)
  linarith only [he]

include hh hr hw in
theorem phase2_eq_scaled : phase2 hm (param h c) = h^16 * phaseDer P 2 := by
  have he := phase2_extraction hw.2.2.1 h
  rw [ray_match hm (by decide : 0 < 20) hh hr hw (axis_pos h),
    ray_match hm (by decide : 0 < 20) hh hr hw (axis_neg h),
    ray_match hm (by decide : 0 < 20) hh hr hw (axis_mid h)] at he
  unfold phase2 axisJet
  field_simp
  apply mul_left_cancel₀ (pow_ne_zero 4 hh)
  linarith only [he]

end
end Sphere.Proofs.M623
