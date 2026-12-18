import SphereWork.M625.Neighborhood
import SphereWork.M625.Pullback

/-!
# Restoring stable directions

In a purely stable direction use the stable Hessian directly. If the
critical component moves, the independent-variable energy supplies a
lower function touching the full energy at the stationary point.
-/

namespace Sphere.Proofs.M625
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section


def SlicePositive (L c : ℝ) (q : Plane) (x : Slice) : Prop :=
  ∀ d : Slice, d ≠ 0 → 0 < deriv (deriv (fun t : ℝ => lifted L c q (x+t • d))) 0

theorem slice_positive {L c δ : ℝ} {W : Family} {P : Profile} {q z : Plane}
    (d : Region L c W P δ) (hq : ‖q‖ < δ) (hx : ‖solution W q z‖ < δ)
    (hg : stationary P q z) (hj : Function.Injective (fderiv ℝ pentInvariant z)) :
    SlicePositive L c q (solution W q z) := by
  let x := solution W q z
  have hx' : ‖x‖ < δ := hx
  have hz : ‖z‖ < δ := (norm_fst_le x).trans_lt hx'
  have hu := d.valid q z hq hz
  intro v hv
  by_cases he : v.1 = 0
  · have he' : v.2 ≠ 0 := fun h => hv (Prod.ext he h)
    have ha : AnalyticAt ℝ (energy L c) ((q,z),x.2+(0:ℝ) • v.2) := by
      rw [zero_smul,add_zero]
      exact hu.stable_an
    have hd := (hessian_line (t := 0) (x := x.2) (v := v.2) ha).deriv
    rw [zero_smul,add_zero] at hd
    have heq : (fun t : ℝ => lifted L c q (solution W q z + t • v)) =
        fun t : ℝ => energy L c ((q,z),x.2+t • v.2) := by
      funext t
      simp [lifted,solution,x,he]
    rw [heq,hd]
    exact hu.stable_pd _ he'
  let u := fun t : ℝ => z+t • v.1
  let w := fun t : ℝ => x.2+t • v.2
  let y := fun t : ℝ => pentInvariant (u t)
  have h₀ : u 0 = z := by simp [u]
  have hw₀ : w 0 = x.2 := by simp [w]
  have ha : AnalyticAt ℝ u 0 := analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  have hb : AnalyticAt ℝ w 0 := analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  have hy : AnalyticAt ℝ y 0 := (invariant_analytic _).comp ha
  have hy₀ : y 0 = pentInvariant z := congrArg pentInvariant h₀
  have hd : deriv y 0 ≠ 0 := by
    have hd₁ : HasDerivAt u v.1 0 := by
      simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const v.1).const_add z
    have hd₂ := ((invariant_analytic (u 0)).differentiableAt.hasFDerivAt.comp_hasDerivAt 0 hd₁).deriv
    change deriv (pentInvariant ∘ u) 0 ≠ 0
    rw [hd₂,h₀]
    exact fun h => he (hj (h.trans (map_zero _).symm))
  let F := fun t => energy L c ((q,u t),w t)
  let G := fun t => P q (y t)
  have hF : AnalyticAt ℝ F 0 :=
    hu.stable_an.comp_of_eq ((analyticAt_const.prod ha).prod hb)
      (by rw [h₀,hw₀]; rfl)
  have hG : AnalyticAt ℝ G 0 := hu.pure_an.comp_of_eq (analyticAt_const.prod hy) (by rw [hy₀])
  have heq : F 0 = G 0 := by
    unfold F G
    rw [h₀,hw₀,hy₀]
    exact hu.recovery.value
  have hl : ∀ᶠ t in 𝓝 0, G t ≤ F t := by
    have hw : ‖w 0‖ < δ := by rw [hw₀]; exact (norm_snd_le x).trans_lt hx'
    have hsmall : ‖u 0‖ < δ := by rwa [h₀]
    filter_upwards [ha.continuousAt.norm.eventually (gt_mem_nhds hsmall),
      hb.continuousAt.norm.eventually (gt_mem_nhds hw)] with t ht hw
    exact (d.valid q (u t) hq ht).lower _ hw
  have han : AnalyticAt ℝ (flat P) (q,y 0) := by rw [hy₀]; exact hu.pure_an
  have ht := (hessian_path (u := y) han hy).deriv
  unfold stationary at hg
  rw [hy₀,hg,zero_apply,add_zero] at ht
  have hpos : 0 < deriv (deriv G) 0 := ht.symm ▸ hu.pure_pd _ hd
  exact hpos.trans_le (second_comparison hF hG heq hl)

end
end Sphere.Proofs.M625
