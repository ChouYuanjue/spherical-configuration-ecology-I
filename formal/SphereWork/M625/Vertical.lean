/-
Adapted for M625 by @inertia42 from the author's M618 (PR #834).
Source at 7332da86fa5c0746ad774e0751fe37cf3533492d, formal/SphereWork/M618/Implicit.lean
https://github.com/Phat-137/spherical-configuration-ecology-I/pull/834
CC BY-NC 4.0, see LICENSE and NOTICE.md. Generalize the common neighborhood and gradient formulas to arbitrary parameters and add a second derivative formula for curves.
-/
import SphereTasks.Part6
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Analytic.Uniqueness

noncomputable section
namespace Sphere.Proofs.M625
open Sphere.Tasks Filter Set
open scoped Topology

variable {V Z : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]

/-- The radii in the individual fibres need not have a uniform lower bound.
Extend the analytic identity through a single ball in the joint domain. -/
theorem uniform_germ [CompleteSpace Z] {g : (A × V) → Z} (hg : AnalyticAt ℝ g 0)
    (he : ∀ᶠ q in 𝓝 (0:A), ∀ᶠ r in 𝓝 (0:V), g (q,r) = 0) :
    ∀ᶠ p in 𝓝 (0:(A × V)), g p = 0 := by
  obtain ⟨ε,hε,ha⟩ := Metric.eventually_nhds_iff.mp hg.eventually_analyticAt
  have hf : ∀ᶠ p in 𝓝 (0:(A × V)), ∀ᶠ r in 𝓝 (0:V), g (p.1,r) = 0 :=
    (continuous_fst.tendsto (0:(A × V))).eventually he
  filter_upwards [hf,Metric.ball_mem_nhds (0:(A × V)) hε] with p hp hm
  rw [Metric.mem_ball,dist_zero_right,Prod.norm_def,max_lt_iff] at hm
  have h : AnalyticOnNhd ℝ (fun r => g (p.1,r)) (Metric.ball (0:V) ε) := by
    intro r h
    have a : AnalyticAt ℝ g (p.1,r) :=
      ha (by rw [dist_zero_right,Prod.norm_def,max_lt_iff]
             exact ⟨hm.1,by simpa [Metric.mem_ball] using h⟩)
    exact a.comp (analyticAt_const.prod analyticAt_id)
  exact h.eqOn_of_preconnected_of_eventuallyEq (fun _ _ => analyticAt_const)
    (convex_ball (0:V) ε).isPreconnected (Metric.mem_ball_self hε) hp
    (show p.2 ∈ Metric.ball (0:V) ε by simpa [Metric.mem_ball] using hm.2)

def grad (f : A × V → ℝ) (p : A × V) : V →L[ℝ] ℝ :=
  fderiv ℝ (fun v => f (p.1,v)) p.2

lemma grad_analytic {f : A × V → ℝ} {p : A × V} (hf : AnalyticAt ℝ f p) :
    AnalyticAt ℝ (grad f) p := by
  let I := ContinuousLinearMap.inr ℝ A V
  let B := (ContinuousLinearMap.compL ℝ V (A × V) ℝ).flip I
  have he : grad f =ᶠ[𝓝 p] B ∘ fderiv ℝ f := by
    filter_upwards [hf.eventually_analyticAt] with p hp
    have a : HasFDerivAt (fun v : V => (p.1,v)) I p.2 :=
      (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id _)
    exact (hp.differentiableAt.hasFDerivAt.comp p.2 a).fderiv
  exact ((B.analyticAt _).comp hf.fderiv).congr he.symm

def hessian (f : A × V → ℝ) (p : A × V) (v w : V) : ℝ :=
  fderiv ℝ (grad f) p (0,v) w

def Positive (f : A × V → ℝ) (p : A × V) : Prop :=
  ∀ v : V, v ≠ 0 → 0 < hessian f p v v

theorem grad_path {f : A × V → ℝ} {a : A} {u : ℝ → V} {t : ℝ}
    (hf : AnalyticAt ℝ f (a,u t)) (hu : AnalyticAt ℝ u t) :
    HasDerivAt (fun r => f (a,u r)) (grad f (a,u t) (deriv u t)) t := by
  have hd : DifferentiableAt ℝ (fun v => f (a,v)) (u t) :=
    hf.differentiableAt.comp (u t) (f := fun v => (a,v)) (by fun_prop)
  exact hd.hasFDerivAt.comp_hasDerivAt _ hu.differentiableAt.hasDerivAt

theorem hessian_path [CompleteSpace V] {f : A × V → ℝ} {a : A} {u : ℝ → V} {t : ℝ}
    (hf : AnalyticAt ℝ f (a,u t)) (hu : AnalyticAt ℝ u t) :
    HasDerivAt (deriv (fun r => f (a,u r)))
      (hessian f (a,u t) (deriv u t) (deriv u t) + grad f (a,u t) (deriv (deriv u) t)) t := by
  have hp : HasDerivAt (fun r => (a,u r)) (0,deriv u t) t :=
    (hasDerivAt_const _ a).prodMk hu.differentiableAt.hasDerivAt
  have he : deriv (fun r => f (a,u r)) =ᶠ[𝓝 t] fun s => grad f (a,u s) (deriv u s) := by
    filter_upwards [hp.continuousAt.eventually hf.eventually_analyticAt,hu.eventually_analyticAt]
      with s hs hv
    exact (grad_path hs hv).deriv
  have hh := (grad_analytic hf).differentiableAt.hasFDerivAt.comp_hasDerivAt t hp
  exact (hh.clm_apply hu.deriv.differentiableAt.hasDerivAt).congr_of_eventuallyEq he

theorem hessian_line [CompleteSpace V] {f : A × V → ℝ} {a : A} {x v : V} {t : ℝ}
    (hf : AnalyticAt ℝ f (a,x+t • v)) :
    HasDerivAt (deriv (fun r : ℝ => f (a,x+r • v))) (hessian f (a,x+t • v) v v) t := by
  let u := fun r : ℝ => x+r • v
  have hu : AnalyticAt ℝ u t := analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  have he : deriv u = fun _ => v := by
    funext r
    exact (show HasDerivAt u v r by
      simpa only [one_smul] using ((hasDerivAt_id' r).smul_const v).const_add x).deriv
  have hh := hessian_path (u := u) hf hu
  rw [he,deriv_const',map_zero,add_zero] at hh
  exact hh

end Sphere.Proofs.M625
