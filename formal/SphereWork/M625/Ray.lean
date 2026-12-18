/-
Adapted for M625 by @inertia42 from the author's M618 (PR #834).
Source at 7332da86fa5c0746ad774e0751fe37cf3533492d, formal/SphereWork/M618/Ray.lean
https://github.com/Phat-137/spherical-configuration-ecology-I/pull/834
CC BY-NC 4.0, see LICENSE and NOTICE.md. Compute the derivative on the π/20 ray at every vertex.
-/
import SphereWork.M625.Pole
import SphereWork.M625.Separation
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Inv

noncomputable section
namespace Sphere.Proofs.M625
open Sphere.Tasks Filter Real
open scoped RealInnerProductSpace Topology

variable {f : ℝ → ℝ} {W : ℝ × ℝ → Points 7} {P : ℝ × ℝ → ℝ}

def φ := π/20
def axis : Plane := (cos φ,sin φ)

def ray (W : Plane → V) (r : ℝ) := pentChart (r • axis) (W (r • axis))

lemma ray_zero (h : reducedPent f W P) : ray W 0 = bipyramid := by
  funext i
  simp [ray,pentChart,h.1,mode_zero]

lemma ray_deriv (h : reducedPent f W P) (i : Fin 7) :
    HasDerivAt (fun r => ray W r i) ((2:ℝ) • criticalMode axis i) 0 := by
  have hj := congrFun (jet_zero h axis) i
  have dw : HasDerivAt (fun r : ℝ => W (r • axis) i) 0 0 := by
    have dz : HasDerivAt (fun r : ℝ => r • axis) axis 0 := by
      simpa using (hasDerivAt_id' (0:ℝ)).smul_const axis
    have hd₁ := (pointCLM i).hasFDerivAt.comp 0 h.2.1.differentiableAt.hasFDerivAt
    rw [← zero_smul ℝ axis] at hd₁
    have hd := hd₁.comp_hasDerivAt 0 dz
    rw [jetOneLinear] at hj
    simp only [Pi.zero_apply] at hj
    rw [zero_smul] at hd
    rw [← hj]; exact hd
  let u := fun r : ℝ => criticalMode (r • axis) i + W (r • axis) i
  have du : HasDerivAt u (criticalMode axis i) 0 := by
    have hcm : HasDerivAt (fun r : ℝ => criticalMode (r • axis) i) (criticalMode axis i) 0 := by
      simp only [mode_smul,Pi.smul_apply]
      simpa using (hasDerivAt_id' (0:ℝ)).smul_const (criticalMode axis i)
    simpa only [add_zero] using! (hcm.add dw)
  have hu : u 0 = 0 := by simp [u,mode_zero,h.1]
  have dn : HasDerivAt (fun r => ‖u r‖^2) 0 0 := by simpa [hu] using du.norm_sq
  have dv := ((dn.const_add 1).inv (by simp [hu])).smul
    (((dn.const_sub 1).smul_const (bipyramid i)).add (du.const_smul (2:ℝ)))
  change HasDerivAt (fun r => (1+‖u r‖^2)⁻¹ • ((1-‖u r‖^2) • bipyramid i + (2:ℝ) • u r)) _ _
  simp only [Pi.inv_apply,hu,norm_zero,zero_pow (by decide : 2 ≠ 0),add_zero,zero_div,neg_zero,zero_smul,zero_add,inv_one,one_smul] at dv
  exact dv

end Sphere.Proofs.M625
