import SphereWork.M625.Vertical
import SphereWork.M625.Model

/-! # The Hessian in the two independent invariants -/

namespace Sphere.Proofs.M625
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section


def flat (P : Profile) (p : Plane × Plane) := P p.1 p.2

theorem grad_value {P : Profile} {q : Plane} (hp : AnalyticAt ℝ (P q) 0) :
    grad (flat P) (q,0) (1,0) = radialDer (P q) 1 ∧
    grad (flat P) (q,0) (0,1) = phaseDer (P q) 1 := by
  rw [radialDer,phaseDer,iteratedDeriv_one,iteratedDeriv_one]
  have hr : HasDerivAt (fun t : ℝ => (t,(0:ℝ))) (1,0) 0 :=
    (hasDerivAt_id' _).prodMk (hasDerivAt_const _ _)
  have hv : HasDerivAt (fun t : ℝ => ((0:ℝ),t)) (0,1) 0 :=
    (hasDerivAt_const _ _).prodMk (hasDerivAt_id' _)
  have h := hp.differentiableAt.hasFDerivAt
  exact ⟨(h.comp_hasDerivAt (f := fun t : ℝ => (t,(0:ℝ))) 0 hr).deriv.symm,
    (h.comp_hasDerivAt (f := fun t : ℝ => ((0:ℝ),t)) 0 hv).deriv.symm⟩

theorem plane_decomp (v : Plane) :
    v = v.1 • ((1,0):Plane) + v.2 • ((0,1):Plane) := by simp

private theorem mixed_entry {P : Profile} (hp : AnalyticAt ℝ (flat P) 0) :
    hessian (flat P) 0 (1,0) (0,1) = mixedPent (P 0) := by
  let p := fun s : ℝ => ((0:Plane),(s,(0:ℝ)))
  have hd : HasDerivAt p (0,(1,0)) 0 :=
    (hasDerivAt_const _ _).prodMk ((hasDerivAt_id' _).prodMk (hasDerivAt_const _ _))
  have h := ((grad_analytic hp).differentiableAt.hasFDerivAt.comp_hasDerivAt (f := p) 0 hd).clm_apply
    (hasDerivAt_const 0 ((0,1):Plane))
  simp only [map_zero,add_zero,Function.comp_apply] at h
  have he : (fun s => deriv (fun t => P 0 (s,t)) 0) =ᶠ[𝓝 0]
      fun s => grad (flat P) (p s) (0,1) := by
    have ht : Tendsto p (𝓝 0) (𝓝 0) := hd.continuousAt
    filter_upwards [ht.eventually hp.eventually_analyticAt] with s hs
    have h₁ : DifferentiableAt ℝ (P 0) (s,0) :=
      hs.differentiableAt.comp (s,0) (f := fun u : Plane => ((0:Plane),u))
        ((differentiableAt_const _).prodMk differentiableAt_id)
    have hv : HasDerivAt (fun t : ℝ => (s,t)) (0,1) 0 :=
      (hasDerivAt_const _ _).prodMk (hasDerivAt_id' _)
    exact (h₁.hasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => (s,t)) 0 hv).deriv
  exact (h.congr_of_eventuallyEq he).deriv.symm

private theorem symmetric {P : Profile} (hp : AnalyticAt ℝ (flat P) 0)
    (h₀ : AnalyticAt ℝ (P 0) 0) (v w : Plane) :
    hessian (flat P) 0 v w = hessian (flat P) 0 w v := by
  let B := ContinuousLinearMap.inr ℝ Plane Plane
  have h : fderiv ℝ (fderiv ℝ (P 0)) 0 = (fderiv ℝ (grad (flat P)) 0).comp B :=
    ((grad_analytic hp).differentiableAt.hasFDerivAt.comp 0 B.hasFDerivAt).fderiv
  have he := (h₀.contDiffAt (n := 2)).isSymmSndFDerivAt (by simp) v w
  rw [h] at he
  exact he

private theorem diagonal {P : Profile} (hp : AnalyticAt ℝ (flat P) 0) (v : Plane) :
    hessian (flat P) 0 v v = iteratedDeriv 2 (fun t : ℝ => P 0 (t • v)) 0 := by
  have h : AnalyticAt ℝ (flat P) ((0:Plane),0+(0:ℝ) • v) := by simp; exact hp
  have he := (hessian_line (x := 0) (v := v) (t := 0) h).deriv.symm
  simp only [zero_smul,zero_add] at he
  rw [iteratedDeriv_succ (n := 1),iteratedDeriv_one]
  exact he

theorem Model.positive {L c : ℝ} {W : Family} {P : Profile} (h : Model L c W P) :
    Positive (flat P) 0 := by
  have hp : AnalyticAt ℝ (flat P) 0 := h.analyticP
  have h₀ := h.reduced.self_of_nhds.2.2.1
  have hr : hessian (flat P) 0 (1,0) (1,0) = radialDer (P 0) 2 := by
    rw [diagonal hp]
    simp [radialDer]
  have hv : hessian (flat P) 0 (0,1) (0,1) = phaseDer (P 0) 2 := by
    rw [diagonal hp]
    simp [phaseDer]
  have hm := mixed_entry hp
  have hm' := (symmetric hp h₀ (0,1) (1,0)).trans hm
  intro v hn
  have expand : hessian (flat P) 0 v v =
      radialDer (P 0) 2*v.1^2 + 2*mixedPent (P 0)*v.1*v.2 + phaseDer (P 0) 2*v.2^2 := by
    rw [← hr,← hv,← hm]
    unfold hessian at hm hm' ⊢
    have he : ((0:Plane),v) =
        v.1 • ((0,(1,0)):Plane × Plane) + v.2 • ((0,(0,1)):Plane × Plane) := by simp
    rw [he,map_add,map_smul,map_smul]
    conv_lhs => arg 2; rw [plane_decomp v]
    simp only [map_add,map_smul,smul_eq_mul,add_apply,smul_apply,hm,hm']
    ring
  rw [expand]
  have hpos := h.radial_pos
  by_cases he : v.2 = 0
  · have h1 : v.1 ≠ 0 := fun hv => hn (Prod.ext hv he)
    simpa [he] using mul_pos hpos (sq_pos_of_ne_zero h1)
  apply pos_of_mul_pos_left _ hpos.le
  have hb := mul_pos (sub_pos.mpr h.determinant) (sq_pos_of_ne_zero he)
  nlinarith only [hb,sq_nonneg (radialDer (P 0) 2*v.1 + mixedPent (P 0)*v.2)]

end
end Sphere.Proofs.M625
