import SphereWork.M622.Identification
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # Control of values and derivatives on a fixed interval -/

namespace Sphere.Proofs.M622
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section

theorem uniform_param {q : Param → Prop} (hq : ∀ᶠ p in 𝓝 0, q p) (b : ℝ) :
    ∀ᶠ h in 𝓝 (0 : ℝ), ∀ c ∈ Icc (0:ℝ) b, q (param h c) := by
  obtain ⟨ε,hε,hball⟩ := Metric.eventually_nhds_iff.mp hq
  have ht : Tendsto (fun h => param h b) (𝓝 0) (𝓝 0) := by
    have h := (show Continuous fun t => param t b by unfold param; fun_prop).tendsto 0
    rw [show param 0 b = 0 by simp [param]] at h
    exact h
  filter_upwards [Metric.tendsto_nhds.mp ht ε hε] with h hh c hc
  apply hball
  refine lt_of_le_of_lt ?_ hh
  rw [dist_zero_right,dist_zero_right,Prod.norm_def,Prod.norm_def]
  exact max_le_max le_rfl (by
    change ‖c*h^6‖ ≤ ‖b*h^6‖
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg hc.1,
      abs_of_nonneg (hc.1.trans hc.2)]
    exact mul_le_mul_of_nonneg_right hc.2 (abs_nonneg _))

theorem rate_control (hm : M610) (hs : M615) {W₀ : Plane → V} {P₀ : Plane → ℝ}
    (hw : reducedPent invOne W₀ P₀) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ p in 𝓝 (0 : Param), DifferentiableAt ℝ (phase hm) p ∧
      |dd (0,1) (phase hm) p - pentKappa| < δ := by
  have h₁ : ContDiffAt ℝ 1 (phase hm) 0 := (phase_smooth hm).of_le (by simp)
  have h₂ : ContDiffAt ℝ ∞ (dd (0,1) (phase hm)) 0 :=
    dd_smooth _ (phase_smooth hm) (by simp)
  have ht := h₂.continuousAt.tendsto
  have hg : HasDerivAt (fun a : ℝ => ((0:ℝ),a)) (0,1) 0 :=
    (hasDerivAt_const 0 (0:ℝ)).prodMk (hasDerivAt_id' _)
  have h₀ : dd (0,1) (phase hm) 0 = pentKappa :=
    (dd_curve (0,1) (g := fun a : ℝ => ((0:ℝ),a))
      (h₁.differentiableAt one_ne_zero) hg).unique (phase_rate hm hs hw)
  rw [h₀] at ht
  filter_upwards [h₁.eventually (by simp),Metric.tendsto_nhds.mp ht δ hδ] with p hp h
  rw [Real.dist_eq] at h
  exact ⟨hp.differentiableAt one_ne_zero,h⟩

theorem coefficient_deriv (hm : M610) {h c : ℝ} (hh : h ≠ 0)
    (hd : DifferentiableAt ℝ (phase hm) (param h c)) :
    HasDerivAt (coefficient hm h) (dd (0,1) (phase hm) (param h c)) c := by
  have hp : HasDerivAt (param h) (h^6 • ((0,1):Param)) c := by
    unfold param
    simpa using (hasDerivAt_const c h).prodMk ((hasDerivAt_id' c).mul_const (h^6))
  have hh₁ := (hd.hasFDerivAt.comp_hasDerivAt c hp).div_const (h^6)
  rw [map_smul,smul_eq_mul,mul_div_cancel_left₀ _ (pow_ne_zero 6 hh)] at hh₁
  exact hh₁

theorem value_estimate {b c ε : ℝ} (hc : 0 < c) (hb : c ≤ b) (hε : 0 < ε)
    {B : ℝ → ℝ}
    (hd : ∀ x ∈ Icc (0:ℝ) b, DifferentiableAt ℝ B x ∧
      |deriv B x - pentKappa| < ε/(b+1)) :
    |B c - (B 0 + c*pentKappa)| < ε := by
  have hsub (x : ℝ) (hx : x ∈ Icc (0:ℝ) c) : x ∈ Icc (0:ℝ) b := ⟨hx.1,hx.2.trans hb⟩
  have hcont : ContinuousOn B (Icc 0 c) :=
    fun x hx => (hd x (hsub x hx)).1.continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ B (Ioo 0 c) :=
    fun x hx => (hd x (hsub x (Ioo_subset_Icc_self hx))).1.differentiableWithinAt
  obtain ⟨x,hx,h⟩ := exists_deriv_eq_slope B hc hcont hdiff
  rw [sub_zero] at h
  have hx' := (hd x (hsub x (Ioo_subset_Icc_self hx))).2
  have he : B c - (B 0 + c*pentKappa) = (deriv B x - pentKappa)*c := by
    rw [h,sub_mul,div_mul_cancel₀ _ hc.ne']
    ring
  have hb' := hc.trans_le hb
  rw [he,abs_mul,abs_of_pos hc]
  calc
    _ < ε/(b+1) * c := mul_lt_mul_of_pos_right hx' hc
    _ ≤ ε/(b+1) * (b+1) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = ε := div_mul_cancel₀ _ (by positivity)

end
end Sphere.Proofs.M622
