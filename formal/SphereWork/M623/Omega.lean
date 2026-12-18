/-
Adapted for M623 by @inertia42 from the author's M622 (PR #852).
Source at 7a5cc2d39c88a6b812c0f5310a567fbaccf1192c, formal/SphereWork/M622/Phase.lean
https://github.com/Phat-137/spherical-configuration-ecology-I/pull/852
CC BY-NC 4.0, see LICENSE and NOTICE.md. Use the second difference on three rays at degree twenty.
-/
import SphereWork.M623.Envelope
import SphereWork.M623.Exponential
import SphereWork.M623.Harmonic

/-! # The derivative of the normalized twentieth-order second difference -/

namespace Sphere.Proofs.M623
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section

open Real

def axisJet (hm : M610) (φ : ℝ) (k : ℕ) := radial k (rayValue hm (axis φ))

theorem axisJet_smooth (hm : M610) (φ : ℝ) (k : ℕ) :
    ContDiffAt ℝ ∞ (axisJet hm φ k) 0 :=
  radial_smooth k (x := (0:Param)) (rayValue_smooth hm _)

def phase2 (hm : M610) (p : Param) :=
  (axisJet hm 0 20 p + axisJet hm (π/2) 20 p - 2*axisJet hm (π/20) 20 p) /
    ((20:ℕ).factorial : ℝ)

theorem phase2_smooth (hm : M610) : ContDiffAt ℝ ∞ (phase2 hm) 0 := by
  unfold phase2
  simp only [div_eq_mul_inv]
  exact (((axisJet_smooth hm _ _).add (axisJet_smooth hm _ _)).sub
    (contDiffAt_const.mul (axisJet_smooth hm _ _))).mul contDiffAt_const

private theorem ray_response (hm : M610) (hs : M615) {W₀ : Plane → V} {P₀ : Plane → ℝ}
    (hw : reducedPent invOne W₀ P₀) (φ : ℝ) :
    HasDerivAt (fun a : ℝ => axisJet hm φ 20 (0,a))
      (((20:ℕ).factorial:ℝ)/3628800 * ∑ i : Fin 5, ringSecond i.val 1 φ ^ 10) 0 := by
  let u := axis φ
  let A := fun i : Fin 5 => ringSecond i.val 1 φ
  let B := weight 0 * low ((0,u),0)
  have he : (fun r => extra (rayChart hm u (0,r))) =ᶠ[𝓝 0]
      fun r => (∑ i, Real.exp (A i*r^2)) + B*r^2 := by
    filter_upwards [eventually_all.mpr
      (fun i : Fin 5 => ring_germ hm hs hw i 1 (Or.inl rfl) φ)] with r hr
    let v := branch hm (0,r • u)
    change peak ((0,r • u),v) + weight 0 * low ((0,r • u),v) = _
    rw [peak_zero,low_smul]
    refine congrArg₂ (fun a b : ℝ => a+b) ?_ ?_
    · exact Finset.sum_congr rfl (fun i _ => congrArg Real.exp (hr i))
    · unfold B
      ring
  have h := jet_response hm u 20
  rw [he.iteratedDeriv_eq 20,exp_sum_twentieth] at h
  exact h

theorem phase2_rate (hm : M610) (hs : M615) {W₀ : Plane → V} {P₀ : Plane → ℝ}
    (hw : reducedPent invOne W₀ P₀) :
    HasDerivAt (fun a : ℝ => phase2 hm (0,a)) (4*pentOmega) 0 := by
  have h := (((ray_response hm hs hw 0).add (ray_response hm hs hw (π/2))).sub
    ((ray_response hm hs hw (π/20)).const_mul 2)).div_const ((20:ℕ).factorial : ℝ)
  rw [mul_left_comm 2,← mul_add,← mul_sub,harmonic] at h
  have he : (((20:ℕ).factorial:ℝ)/3628800 * (4*(5*(pentAmp 1)^10/512))) /
      ((20:ℕ).factorial : ℝ) = 4*pentOmega := by
    unfold pentOmega
    norm_num [Nat.factorial]
    ring
  rw [he] at h
  exact h

end
end Sphere.Proofs.M623
