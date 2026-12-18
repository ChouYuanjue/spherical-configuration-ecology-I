/-
Adapted for M625 by @inertia42 from the author's M618 (PR #834).
Source at 7332da86fa5c0746ad774e0751fe37cf3533492d, formal/SphereWork/M618/StableEnergy.lean
https://github.com/Phat-137/spherical-configuration-ecology-I/pull/834
CC BY-NC 4.0, see LICENSE and NOTICE.md. Use both independent coordinates and the actual tuned potential; positivity comes from variation along an analytic arc.
-/
import SphereWork.M625.Variation
import SphereWork.M625.Convexity
import SphereWork.M625.Invariant

/-! # Analytic energy on the stable fibres and positivity at the critical point -/

namespace Sphere.Proofs.M625
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section


abbrev Key := Plane × Plane
abbrev Domain := Key × S

def energy (L c : ℝ) (x : Domain) := Energy (dot (potential L c x.1.1)) (chart (x.1.2,x.2))

theorem kernel_near {L c : ℝ} {W : Family} {P : Profile} (h : Model L c W P) :
    ∀ᶠ p in 𝓝 ((0:Plane),bipyramid), KernelAnalytic (potential L c p.1) p.2 := by
  have he (i j : I) : ∀ᶠ p in 𝓝 ((0:Plane),bipyramid), i < j →
      AnalyticAt ℝ (potential L c p.1) ⟪p.2 i,p.2 j⟫ := by
    by_cases hij : i < j
    · have ht : Continuous (fun p : Plane × V => (p.1,⟪p.2 i,p.2 j⟫)) := by fun_prop
      have ha := h.kernel _ ⟨i,j,hij,rfl⟩
      filter_upwards [(ht.tendsto _).eventually ha.eventually_analyticAt] with p hp _
      exact hp.comp (f := fun t : ℝ => (p.1,t)) (analyticAt_const.prod analyticAt_id)
    · exact Eventually.of_forall fun _ hn => (hij hn).elim
  filter_upwards [eventually_all.mpr fun i => eventually_all.mpr (he i)] with p hp
  rintro _ ⟨i,j,hij,rfl⟩
  exact hp i j hij

theorem energy_analytic {L c : ℝ} {W : Family} {P : Profile} (h : Model L c W P) :
    AnalyticAt ℝ (energy L c) 0 := by
  have hc (i : I) : AnalyticAt ℝ (fun x : Domain => chart (x.1.2,x.2) i) 0 := by
    have hh : AnalyticAt ℝ (fun x : Domain => (x.1.2,x.2)) 0 :=
      (analyticAt_snd.comp analyticAt_fst).prod analyticAt_snd
    exact ((pointCLM i).analyticAt _).comp ((chart_analytic _).comp hh)
  unfold energy Energy dot
  apply Finset.analyticAt_fun_sum
  intro i _
  apply Finset.analyticAt_fun_sum
  intro j hj
  have he := (show AnalyticAt ℝ (fun x : Domain => x.1.1) 0 from
    analyticAt_fst.comp analyticAt_fst).prod (dot_analytic (hc i) (hc j))
  apply (h.kernel _ ⟨i,j,(Finset.mem_filter.mp hj).2,rfl⟩).comp_of_eq he
  change ((0:Plane),⟪chart 0 i,chart 0 j⟫) = _
  rw [chart_zero]

theorem energy_positive {L c : ℝ} {W : Family} {P : Profile} (h : Model L c W P) :
    Positive (energy L c) 0 := by
  intro v hv
  have htan : Tangent bipyramid v.val := (show inStableBlock v.val from v.property).1.1
  have ha := normal_arc unit_P htan
  have hker : KernelAnalytic (potential L c 0) bipyramid := (kernel_near h).self_of_nhds
  have he := ha.variation hker h.minimum.1
  have hs : (fun t : ℝ => energy L c (0,t • v)) =
      fun t => Energy (dot (potential L c 0)) (normal bipyramid (t • v.val)) := by
    funext t
    change Energy _ (chart (0,t • v)) = _
    rw [chart_normal]
    simp [displacement,mode_zero]
  have hf : AnalyticAt ℝ (energy L c) ((0:Key),0+(0:ℝ) • v) := by
    simp
    exact energy_analytic h
  have hd := (hessian_line (t := 0) (x := 0) (v := v) hf).deriv.symm
  simp only [zero_smul,zero_add,hs,he,second_smul] at hd
  change 0 < hessian (energy L c) (0,0) v v
  rw [hd]
  exact mul_pos (by norm_num) (h.stable_pos v.val v.property (fun e => hv (Subtype.ext e)))

end
end Sphere.Proofs.M625
