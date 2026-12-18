/-
Adapted for M623 by @inertia42 from the author's M622 (PR #852).
Source at 7a5cc2d39c88a6b812c0f5310a567fbaccf1192c, formal/SphereWork/M622/Uniform.lean
https://github.com/Phat-137/spherical-configuration-ecology-I/pull/852
CC BY-NC 4.0, see LICENSE and NOTICE.md. The derivative estimates and mean value argument are adapted for two Hessian entries.
-/
import SphereWork.M623.Hessian
import SphereWork.M623.Uniform

/-! # Uniform control of the three Hessian entries at small scale -/

namespace Sphere.Proofs.M623
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section


theorem omega_positive (hs : M615) : 0 < pentOmega := by
  have ha : pentAmp 1 < 0 := by linarith [hs.1]
  unfold pentOmega
  rw [show 10 = 5*2 by rfl,pow_mul]
  exact div_pos (mul_pos (by norm_num) (sq_pos_of_ne_zero (pow_ne_zero 5 ha.ne))) (by norm_num)

def crossBound (hm : M610) := |dd (0,1) (cross hm) 0| + 1

theorem crossBound_pos (hm : M610) : 0 < crossBound hm := by unfold crossBound; positivity

structure Controlled (hm : M610) (p : Param) : Prop where
  ready : chartReady hm p
  pure_gt : 1 < pure hm p
  cross_diff : DifferentiableAt ℝ (cross hm) p
  cross_lt : |dd (0,1) (cross hm) p| < crossBound hm
  phase_diff : DifferentiableAt ℝ (phase2 hm) p
  phase_gt : 3*pentOmega < dd (0,1) (phase2 hm) p

private theorem pure_origin (hm : M610) (hq : M613) {W₀ : Plane → V} {P₀ : Plane → ℝ}
    (hw : reducedPent invOne W₀ P₀) : pure hm 0 = 1440/13 := by
  have hlim := (pure_smooth hm).continuousAt.tendsto.comp zero_param_limit
  apply tendsto_nhds_unique hlim
  apply tendsto_const_nhds.congr'
  filter_upwards [zero_param_limit.eventually (ready_near hm),self_mem_nhdsWithin] with h hr hp
  have hu : 0 < h := hp
  have hv : reducedPent (tunedPent (h^2)⁻¹ 0 0) W₀ P₀ := by rw [no_tuning]; exact hw
  exact ((pure_eq hm hu.ne' hr hv).trans (hq.2 W₀ P₀ hw).1).symm

theorem control_near (hm : M610) (hs : M615) (hq : M613) {W₀ : Plane → V} {P₀ : Plane → ℝ}
    (hw : reducedPent invOne W₀ P₀) : ∀ᶠ p in 𝓝 0, Controlled hm p := by
  have h₁ : ContDiffAt ℝ 1 (phase2 hm) 0 := (phase2_smooth hm).of_le (by simp)
  have h₂ : ContDiffAt ℝ 1 (cross hm) 0 := (cross_smooth hm).of_le (by simp)
  have hg : HasDerivAt (fun a : ℝ => ((0:ℝ),a)) (0,1) 0 :=
    (hasDerivAt_const 0 (0:ℝ)).prodMk (hasDerivAt_id' _)
  have h₀ : dd (0,1) (phase2 hm) 0 = 4*pentOmega :=
    (dd_curve (0,1) (g := fun a : ℝ => ((0:ℝ),a))
      (h₁.differentiableAt one_ne_zero) hg).unique (phase2_rate hm hs hw)
  have hphase : 3*pentOmega < dd (0,1) (phase2 hm) 0 := by
    rw [h₀]
    linarith [omega_positive hs]
  have hcross : |dd (0,1) (cross hm) 0| < crossBound hm := by
    unfold crossBound
    linarith
  have hpure : 1 < pure hm 0 := by rw [pure_origin hm hq hw]; norm_num
  have ht := (dd_smooth (0,1) (phase2_smooth hm) (m := ∞) (by simp)).continuousAt
  have hu := (dd_smooth (0,1) (cross_smooth hm) (m := ∞) (by simp)).continuousAt
  filter_upwards [ready_near hm,(pure_smooth hm).continuousAt.eventually (lt_mem_nhds hpure),
    h₁.eventually (by simp),h₂.eventually (by simp),ht.eventually (lt_mem_nhds hphase),
    hu.abs.eventually (gt_mem_nhds hcross)] with p hr hv hp hc hq hx
  exact ⟨hr,hv,hc.differentiableAt one_ne_zero,hx,hp.differentiableAt one_ne_zero,hq⟩

theorem scaled_difference (f : Param → ℝ) {h c : ℝ} (hc : 0 < c)
    (hd : ∀ x ∈ Icc (0:ℝ) c, DifferentiableAt ℝ f (param h x)) :
    ∃ x ∈ Icc (0:ℝ) c,
      f (param h c) - f (param h 0) = c*h^6*dd (0,1) f (param h x) := by
  have hder (x : ℝ) (hx : x ∈ Icc (0:ℝ) c) :
      HasDerivAt (f ∘ param h) (h^6*dd (0,1) f (param h x)) x := by
    have hp : HasDerivAt (param h) (h^6 • ((0,1):Param)) x := by
      unfold param
      simpa using (hasDerivAt_const x h).prodMk ((hasDerivAt_id' x).mul_const (h^6))
    have hh := (hd x hx).hasFDerivAt.comp_hasDerivAt x hp
    rw [map_smul,smul_eq_mul] at hh
    exact hh
  have hcont : ContinuousOn (f ∘ param h) (Icc 0 c) :=
    fun x hx => (hder x hx).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ (f ∘ param h) (Ioo 0 c) :=
    fun x hx => (hder x (Ioo_subset_Icc_self hx)).differentiableAt.differentiableWithinAt
  obtain ⟨x,hx,he⟩ := exists_deriv_eq_slope (f ∘ param h) hc hcont hdiff
  have hx' := Ioo_subset_Icc_self hx
  rw [(hder x hx').deriv,sub_zero] at he
  exact ⟨x,hx',by simpa [mul_assoc,mul_left_comm,mul_comm] using ((eq_div_iff hc.ne').mp he).symm⟩

end
end Sphere.Proofs.M623
