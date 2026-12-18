import SphereWork.M623.Extract

/-! # The fourth derivative along the zero-phase ray -/

namespace Sphere.Proofs.M623
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section


private theorem square_composition {g : ℝ → ℝ} (hg : AnalyticAt ℝ g 0) (h : ℝ) :
    2*iteratedDeriv 4 (fun r => g ((h*r)^2)) 0 =
      (4:ℕ).factorial * h^4 * iteratedDeriv 2 g 0 := by
  let D := dslope (dslope g 0) 0
  let B := dslope g 0 0
  have hD : AnalyticAt ℝ D 0 := (hg.dslope 0).dslope 0
  have he (t : ℝ) : g t = g 0 + (B*t^1 + t^2*D t) := by
    have h₁ := sub_smul_dslope g 0 t
    have h₂ := sub_smul_dslope (dslope g 0) 0 t
    simp only [sub_zero,smul_eq_mul] at h₁ h₂
    unfold B D
    linear_combination -h₁ - t*h₂
  have h₂ : iteratedDeriv 2 g 0 = 2*D 0 := by
    have hg' := funext he
    have hd : ContDiffAt ℝ 2 D 0 := hD.contDiffAt
    conv_lhs => rw [hg',iteratedDeriv_const_add (by decide : 0 < 2)]
    rw [iteratedDeriv_fun_add (g := fun t => t^2*D t) (by fun_prop) (by fun_prop),
      iteratedDeriv_const_mul_field,iteratedDeriv_fun_pow_zero,top_coefficient 2 hd]
    norm_num [Nat.factorial]
  let F := fun r : ℝ => h^4*D ((h*r)^2)
  have hF : ContDiffAt ℝ 4 F 0 := by
    have hd : ContDiffAt ℝ 4 D ((h*0)^2) := by simpa using (hD.contDiffAt (n := 4))
    exact contDiffAt_const.mul (hd.comp 0 (show ContDiffAt ℝ 4 (fun r : ℝ => (h*r)^2) 0
      by fun_prop))
  have hfun : (fun r => g ((h*r)^2)) = fun r =>
      g 0 + (B*h^2*r^2 + r^4*F r) := by
    funext r
    rw [he ((h*r)^2)]
    unfold F
    ring
  rw [hfun,iteratedDeriv_const_add (by decide : 0 < 4),
    iteratedDeriv_fun_add (g := fun t => t^4*F t) (by fun_prop) (by fun_prop),
    iteratedDeriv_const_mul_field,iteratedDeriv_fun_pow_zero,top_coefficient 4 hF,h₂]
  norm_num [F]
  ring

theorem radial_extraction {P : Plane → ℝ} (hp : AnalyticAt ℝ P 0) (h : ℝ) :
    2*radial 4 (probe P h) 0 = (4:ℕ).factorial * h^4 * radialDer P 2 := by
  have h₁ : AnalyticAt ℝ (fun t : ℝ => (t,(0:ℝ))) 0 :=
    analyticAt_id.prod analyticAt_const
  have hp' : AnalyticAt ℝ P (((0:ℝ),(0:ℝ))) := hp
  have hg : AnalyticAt ℝ (fun t => P (t,0)) 0 := hp'.comp (f := fun t : ℝ => (t,(0:ℝ))) h₁
  simpa only [radial,probe,zero_mul,radialDer] using square_composition hg h

end
end Sphere.Proofs.M623
