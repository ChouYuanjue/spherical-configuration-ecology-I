import SphereWork.M622.Envelope
import SphereWork.M622.Exponential
import SphereWork.M622.Harmonic

/-! # The λ derivative of the normalized phase difference -/

namespace Sphere.Proofs.M622
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section

open Real

def phase (hm : M610) (p : Param) :=
  (rayJet hm (axis 0) p - rayJet hm (axis (π/2)) p) / (2 * (10:ℕ).factorial : ℝ)

theorem phase_smooth (hm : M610) : ContDiffAt ℝ ∞ (phase hm) 0 := by
  unfold phase
  simp only [div_eq_mul_inv]
  exact ((rayJet_smooth hm _).sub (rayJet_smooth hm _)).mul contDiffAt_const

private theorem ray_response (hm : M610) (hs : M615) {W₀ : Plane → V} {P₀ : Plane → ℝ}
    (hw : reducedPent invOne W₀ P₀) (φ : ℝ) :
    HasDerivAt (fun a : ℝ => rayJet hm (axis φ) (0,a))
      (((10:ℕ).factorial:ℝ)/120 * ∑ i : Fin 5, ringSecond i.val 1 φ ^ 5) 0 := by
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
  have h := jet_response hm u
  rw [he.iteratedDeriv_eq 10,exp_sum_tenth] at h
  exact h

theorem phase_rate (hm : M610) (hs : M615) {W₀ : Plane → V} {P₀ : Plane → ℝ}
    (hw : reducedPent invOne W₀ P₀) :
    HasDerivAt (fun a : ℝ => phase hm (0,a)) pentKappa 0 := by
  have h := ((ray_response hm hs hw 0).sub
    (ray_response hm hs hw (π/2))).div_const (2 * (10:ℕ).factorial : ℝ)
  rw [← mul_sub,harmonic] at h
  have he : (((10:ℕ).factorial:ℝ)/120 * (2 * (5*(pentAmp 1)^5/16))) /
      (2 * (10:ℕ).factorial : ℝ) = pentKappa := by
    unfold pentKappa
    norm_num [Nat.factorial]
    ring
  rw [he] at h
  exact h

end
end Sphere.Proofs.M622
