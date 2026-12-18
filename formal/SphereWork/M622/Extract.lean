import SphereWork.M622.Partial
import SphereWork.M622.Stable

/-!
# Reading the phase derivative off two rays

Vary the coefficient of the second invariant continuously from −1 to 1.
Its derivative contributes exactly the factor r¹⁰. At degree ten only the
value of the remaining smooth factor at zero is needed.
-/

namespace Sphere.Proofs.M622
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section

def probe (P : Plane → ℝ) (h : ℝ) (p : ℝ × ℝ) :=
  P ((h*p.2)^2, p.1*(h*p.2)^10)

private theorem phase_eq_dd {P : Plane → ℝ} (hp : AnalyticAt ℝ P 0) :
    phaseDer P 1 = dd (0,1) P 0 := by
  rw [phaseDer,iteratedDeriv_one]
  have h : HasDerivAt (fun t : ℝ => ((0:ℝ),t)) (0,1) 0 :=
    (hasDerivAt_const 0 (0:ℝ)).prodMk (hasDerivAt_id' _)
  exact (dd_curve (0,1) (g := fun t : ℝ => ((0:ℝ),t)) hp.differentiableAt h).deriv

private theorem probe_slope {P : Plane → ℝ} (hp : AnalyticAt ℝ P 0) (h a : ℝ) :
    HasDerivAt (radial 10 (probe P h))
      ((10:ℕ).factorial * (h^10 * phaseDer P 1)) a := by
  let p (t : ℝ × ℝ) : Plane := ((h*t.2)^2,t.1*(h*t.2)^10)
  have p0 : p (a,0) = 0 := by simp [p]
  have hs : ContDiffAt ℝ ∞ P (p (a,0)) := by rw [p0]; exact hp.contDiffAt
  have hprobe : ContDiffAt ℝ ∞ (probe P h) (a,0) :=
    hs.comp (a,0) (show ContDiffAt ℝ ∞ p (a,0) by unfold p; fun_prop)
  have ht := radial_deriv 10 hprobe
  let g (r : ℝ) := h^10 * dd (0,1) P (p (a,r))
  have hg : ContDiffAt ℝ 10 g 0 := by
    have hd : ContDiffAt ℝ 10 (dd (0,1) P) (p (a,0)) := dd_smooth _ hs (by simp)
    have hg₁ := hd.comp 0 (show ContDiffAt ℝ 10 (fun r => p (a,r)) 0 by unfold p; fun_prop)
    exact contDiffAt_const.mul hg₁
  have he : (fun r => deriv (fun b => probe P h (b,r)) a) =ᶠ[𝓝 0]
      (fun r => r^10 * g r) := by
    have hu : ContDiffAt ℝ 1 P (p (a,0)) := hs.of_le (by simp)
    have hv : Continuous (fun r => p (a,r)) := by unfold p; fun_prop
    filter_upwards [(hv.tendsto 0).eventually (hu.eventually (by simp))] with r hr
    have hd : HasDerivAt (fun b => p (b,r)) ((h*r)^10 • ((0,1):Plane)) a := by
      simpa [p] using (hasDerivAt_const a ((h*r)^2)).prodMk
        ((hasDerivAt_id' a).mul_const ((h*r)^10))
    have hder := (hr.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt a
      (f := fun b => p (b,r)) hd
    change deriv (P ∘ fun b => p (b,r)) a = _
    rw [hder.deriv,map_smul,smul_eq_mul,mul_pow]
    unfold g dd
    ring
  have h0 : g 0 = h^10 * phaseDer P 1 := by unfold g; rw [p0,phase_eq_dd hp]
  rw [he.iteratedDeriv_eq 10,top_coefficient _ hg,h0] at ht
  exact ht

theorem phase_extraction {P : Plane → ℝ} (hp : AnalyticAt ℝ P 0) (h : ℝ) :
    radial 10 (probe P h) 1 - radial 10 (probe P h) (-1) =
      2 * (10:ℕ).factorial * h^10 * phaseDer P 1 := by
  let K := (10:ℕ).factorial * (h^10 * phaseDer P 1)
  let f := fun a => radial 10 (probe P h) a - a*K
  have hf (a : ℝ) : HasDerivAt f 0 a := by
    have hd := (probe_slope hp h a).sub ((hasDerivAt_id' a).mul_const K)
    simp only [one_mul,K,sub_self] at hd
    exact hd
  have he := is_const_of_deriv_eq_zero (fun a => (hf a).differentiableAt)
    (fun a => (hf a).deriv) 1 (-1)
  unfold f K at he
  linarith

end
end Sphere.Proofs.M622
