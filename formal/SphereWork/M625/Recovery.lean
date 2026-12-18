/-
Adapted for M625 by @inertia42 from the author's M618 (PR #834).
Source at 7332da86fa5c0746ad774e0751fe37cf3533492d, formal/SphereWork/M618/StableEnergy.lean
https://github.com/Phat-137/spherical-configuration-ecology-I/pull/834
CC BY-NC 4.0, see LICENSE and NOTICE.md. Recover both stable stationarity and the invariant energy identity in four independent variables.
-/
import SphereWork.M625.Energy

/-!
# A common domain for the joint reduction

The pointwise minimizing radii in the hypothesis may shrink as the
parameters vary. Continue the analytic identities through a fixed ball.
-/

namespace Sphere.Proofs.M625
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section


theorem invariant_analytic (z : Plane) : AnalyticAt ℝ pentInvariant z := by
  have hx : AnalyticAt ℝ (fun w : Plane => w.1) z := analyticAt_fst
  have hy : AnalyticAt ℝ (fun w : Plane => w.2) z := analyticAt_snd
  unfold pentInvariant tenthHarmonic
  refine ((hx.fun_pow 2).add (hy.fun_pow 2)).prod ?_
  exact (((((hx.fun_pow 10).sub
    ((analyticAt_const.mul (hx.fun_pow 8)).mul (hy.fun_pow 2))).add
    ((analyticAt_const.mul (hx.fun_pow 6)).mul (hy.fun_pow 4))).sub
    ((analyticAt_const.mul (hx.fun_pow 4)).mul (hy.fun_pow 6))).add
    ((analyticAt_const.mul (hx.fun_pow 2)).mul (hy.fun_pow 8))).sub (hy.fun_pow 10)

theorem invariant_zero : pentInvariant 0 = 0 := by
  simp [pentInvariant,tenthHarmonic]

private theorem stable_projection : ∃ A : V →L[ℝ] S, ∀ v : S, A v.val = v := by
  obtain ⟨A,ha⟩ := stable.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr stable.subtype_injective)
  exact ⟨A.toContinuousLinearMap,fun v => DFunLike.congr_fun ha v⟩

def projection := stable_projection.choose

def graph (W : Family) (p : Key) := projection (W p.1 p.2)

variable {L c : ℝ} {W : Family} {P : Profile} (h : Model L c W P)

include h in
theorem graph_zero : graph W 0 = 0 := by
  change projection (W 0 0) = 0
  rw [h.reduced.self_of_nhds.1,map_zero]

include h in
theorem graph_analytic : AnalyticAt ℝ (graph W) 0 := (projection.analyticAt _).comp h.analyticW

structure GraphAt (L c : ℝ) (W : Family) (P : Profile) (p : Key) : Prop where
  stable : (graph W p).val = W p.1 p.2
  stationary : grad (energy L c) (p,graph W p) = 0
  value : energy L c (p,graph W p) = P p.1 (pentInvariant p.2)

include h in
private theorem fiberwise : ∀ᶠ q in 𝓝 (0:Plane), ∀ᶠ z in 𝓝 (0:Plane), GraphAt L c W P (q,z) := by
  filter_upwards [h.reduced] with q hq
  obtain ⟨_,_,_,δ,hδ,hmin⟩ := hq
  filter_upwards [Metric.ball_mem_nhds (0:Plane) hδ] with z hz
  obtain ⟨hs,hb,he,hl⟩ := hmin z (by simpa [Metric.mem_ball] using hz)
  let v : S := ⟨W q z,hs⟩
  have hv : graph W (q,z) = v := stable_projection.choose_spec v
  have hm : IsLocalMin (fun w : S => energy L c ((q,z),w)) v := by
    have hball : ∀ᶠ w : S in 𝓝 v, ‖w‖ < δ :=
      continuous_norm.continuousAt.eventually (gt_mem_nhds (show ‖v‖ < δ from hb))
    filter_upwards [hball] with w hw
    by_cases eq : w = v
    · rw [eq]
    · exact le_of_lt (he.symm.trans_lt (hl w.val w.property hw
        (fun e => eq (Subtype.ext e))))
  constructor <;> rw [hv]
  · exact hm.fderiv_eq_zero
  · exact he.symm

include h in
theorem graph_near : ∀ᶠ p in 𝓝 0, GraphAt L c W P p := by
  let u := graph W
  let H := fun p : Key =>
    ((u p).val - W p.1 p.2,grad (energy L c) (p,u p),
      energy L c (p,u p)-P p.1 (pentInvariant p.2))
  have au := graph_analytic h
  have hg : AnalyticAt ℝ (fun p => (p,u p)) 0 := analyticAt_id.prod au
  have hz : ((0:Key),u 0) = (0:Domain) := by simp [u,graph_zero h]
  have hj : AnalyticAt ℝ (fun p : Key => (p.1,pentInvariant p.2)) 0 :=
    analyticAt_fst.prod ((invariant_analytic _).comp analyticAt_snd)
  have he : AnalyticAt ℝ (fun p : Key => P p.1 (pentInvariant p.2)) 0 :=
    h.analyticP.comp_of_eq hj (by simp [invariant_zero])
  have ah : AnalyticAt ℝ H 0 :=
    (((stable.subtypeL.analyticAt _).comp au).sub h.analyticW).prod
      (((grad_analytic (energy_analytic h)).comp_of_eq hg hz).prod
        (((energy_analytic h).comp_of_eq hg hz).sub he))
  have hv : ∀ᶠ p in 𝓝 0, H p = 0 := by
    apply uniform_germ ah
    filter_upwards [fiberwise h] with q hq
    filter_upwards [hq] with z ht
    exact Prod.ext (sub_eq_zero.mpr ht.stable)
      (Prod.ext ht.stationary (sub_eq_zero.mpr ht.value))
  filter_upwards [hv] with p hp
  exact ⟨sub_eq_zero.mp (congrArg Prod.fst hp),
    congrArg (fun a => a.2.1) hp,sub_eq_zero.mp (congrArg (fun a => a.2.2) hp)⟩

end
end Sphere.Proofs.M625
