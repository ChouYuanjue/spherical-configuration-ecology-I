import SphereWork.M625.Invariant

/-!
# Moving the stationary point to an arbitrary nearby pair of invariants

The two diagonal entries of the parameter differential are nonzero. Its
first row is exact on a neighborhood by the radial formula and balance.
-/

namespace Sphere.Proofs.M625
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section


def system (P : Profile) (x : Plane × Plane) : Plane :=
  (grad (flat P) (x.2,x.1) (1,0),grad (flat P) (x.2,x.1) (0,1))

def response (P : Profile) : Plane →L[ℝ] Plane :=
  fderiv ℝ (system P) 0 ∘L ContinuousLinearMap.inr ℝ Plane Plane

variable {L c : ℝ} {W : Family} {P : Profile} (h : Model L c W P)

include h in
theorem system_analytic : AnalyticAt ℝ (system P) 0 := by
  have hs : AnalyticAt ℝ (fun x : Plane × Plane => (x.2,x.1)) 0 :=
    analyticAt_snd.prod analyticAt_fst
  have hp : AnalyticAt ℝ (flat P) 0 := h.analyticP
  have hg := (grad_analytic hp).comp_of_eq hs rfl
  have he (v : Plane) := ((ContinuousLinearMap.apply ℝ ℝ v).analyticAt _).comp hg
  exact (he (1,0)).prod (he (0,1))

include h in
private theorem response_line (v : Plane) :
    HasDerivAt (fun t : ℝ => system P (0,t • v)) (response P v) 0 := by
  let p := fun t : ℝ => ((0:Plane),t • v)
  have hz : p 0 = 0 := by simp [p]
  have hd : HasDerivAt p (0,v) 0 := by
    simpa only [one_smul] using (hasDerivAt_const 0 (0:Plane)).prodMk
      ((hasDerivAt_id' (0:ℝ)).smul_const v)
  have hu : HasFDerivAt (system P) (fderiv ℝ (system P) 0) (p 0) := by
    rw [hz]
    exact (system_analytic h).differentiableAt.hasFDerivAt
  exact hu.comp_hasDerivAt 0 hd

include h in
private theorem first_row (v : Plane) :
    (response P v).1 = 10*(v.1*criticalD (expPot 2)) := by
  have hd : HasDerivAt (fun t : ℝ => (system P (0,t • v)).1) (response P v).1 0 :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 (response_line h v)
  have ht : Tendsto (fun t : ℝ => t • v) (𝓝 0) (𝓝 0) := by
    simpa using (show Continuous (fun t : ℝ => t • v) by fun_prop).tendsto 0
  have he : (fun t : ℝ => 10*(t*v.1*criticalD (expPot 2))) =ᶠ[𝓝 0]
      (fun t : ℝ => (system P (0,t • v)).1) := by
    filter_upwards [ht.eventually h.reduced,ht.eventually h.radial] with t hr hv
    exact (hv.symm.trans (grad_value hr.2.2.1).1.symm)
  have hu := (((hasDerivAt_id' (0:ℝ)).mul_const v.1).mul_const (criticalD (expPot 2))).const_mul 10
  rw [one_mul] at hu
  exact (hd.congr_of_eventuallyEq he).unique hu

include h in
private theorem second_diagonal : (response P (0,1)).2 < 0 := by
  have hd : HasDerivAt (fun t : ℝ => (system P (0,t • ((0,1):Plane))).2)
      (response P (0,1)).2 0 :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 (response_line h (0,1))
  have ht : Tendsto (fun t : ℝ => ((0:ℝ),t)) (𝓝 0) (𝓝 0) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have he : (fun t => phaseDer (P (0,t)) 1) =ᶠ[𝓝 0]
      (fun t : ℝ => (system P (0,t • ((0,1):Plane))).2) := by
    filter_upwards [ht.eventually h.reduced] with t hr
    rw [show t • ((0,1):Plane) = (0,t) by simp]
    exact (grad_value hr.2.2.1).2.symm
  rw [← (hd.congr_of_eventuallyEq he).deriv]
  exact h.phase_rate

include h in
theorem response_regular : (response P).IsInvertible := by
  have hj : Function.Injective (response P).toLinearMap := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    change response P v = 0 at hv
    have h₁ := first_row h v
    rw [hv,Prod.fst_zero] at h₁
    have hz : v.1 = 0 :=
      (mul_eq_zero.mp ((mul_eq_zero.mp h₁.symm).resolve_left (by norm_num))).resolve_right
        h.transverse
    have h₂ := congrArg Prod.snd hv
    have he : v = v.2 • ((0,1):Plane) := Prod.ext (by simp [hz]) (by simp)
    rw [he,map_smul,Prod.smul_snd,smul_eq_mul,Prod.snd_zero] at h₂
    exact Prod.ext hz ((mul_eq_zero.mp h₂).resolve_right (second_diagonal h).ne)
  have hs := LinearMap.injective_iff_surjective.mp hj
  exact ⟨(LinearEquiv.ofBijective _ ⟨hj,hs⟩).toContinuousLinearEquiv,rfl⟩

include h in
theorem solve_parameters : ∃ q : Plane → Plane, Tendsto q (𝓝 0) (𝓝 0) ∧
    ∀ᶠ u in 𝓝 0, grad (flat P) (q u,u) = 0 := by
  have hs : ContDiffAt ℝ 1 (system P) 0 := (system_analytic h).contDiffAt
  have hz : system P 0 = 0 := by
    obtain ⟨h₁,h₂⟩ := grad_value h.reduced.self_of_nhds.2.2.1
    refine Prod.ext (h₁.trans ?_) (h₂.trans h.phase_zero)
    rw [h.radial.self_of_nhds]
    simp
  let q := hs.implicitFunction one_ne_zero (response_regular h)
  have hq : q 0 = 0 := hs.implicitFunction_apply_self _ _
  have hcont : ContinuousAt q 0 := (hs.contDiffAt_implicitFunction _ _).continuousAt
  refine ⟨q,by simpa only [hq] using hcont.tendsto,?_⟩
  have he := hs.eventually_apply_implicitFunction one_ne_zero (response_regular h)
  filter_upwards [he] with u hu
  have heq : system P (u,q u) = 0 := hu.trans hz
  have h₁ : grad (flat P) (q u,u) (1,0) = 0 := congrArg Prod.fst heq
  have h₂ : grad (flat P) (q u,u) (0,1) = 0 := congrArg Prod.snd heq
  apply ContinuousLinearMap.ext
  intro v
  rw [plane_decomp v,map_add,map_smul,map_smul,h₁,h₂]
  simp

end
end Sphere.Proofs.M625
