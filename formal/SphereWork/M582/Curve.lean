import SphereWork.M582.Locate
import SphereWork.M582.Chart

noncomputable section
namespace Sphere.Proofs.M582Work
open Sphere.Tasks Filter Metric Set
open scoped RealInnerProductSpace BigOperators Topology NNReal

variable {n : ℕ} {F : Points n → ℝ} {Y v : Points n}

lemma low_tangent (hF : ContDiff ℝ 2 F) (cy : Configuration Y) (m : Lowest F Y)
    (t : Tangent Y v) : fderiv ℝ F Y v = 0 := by
  have hm : IsLocalMin (fun s => F (sphericalPath Y v s)) (0 : ℝ) := by
    filter_upwards with s
    rw [sphere_zero]
    exact m.2 _ (fun i => Circle.sphericalPath_norm Y v cy t i s)
  exact hm.hasDerivAt_eq_zero
    ((hF.differentiable (by decide) Y).hasFDerivAt.comp_hasDerivAt_of_eq
      0 (sphere_deriv Y v) (sphere_zero Y v).symm)

private lemma radial_accel {c : ℝ → Points n}
    (hc : ContDiff ℝ 2 c) (uc : ∀ t, UnitPoints (c t)) (c0 : c 0 = Y)
    (dc : HasDerivAt c v 0) (i : Fin n) :
    ⟪Y i,deriv (deriv c) 0 i⟫ + ‖v i‖^2 = 0 := by
  have d (t) := hasDerivAt_pi.mp (hc.differentiable (by decide) t).hasDerivAt i
  have eq (t : ℝ) : ⟪c t i, deriv c t i⟫ = 0 := by
    have a := (d t).inner ℝ (d t)
    have e : (fun s => ⟪c s i,c s i⟫) = fun _ : ℝ => (1:ℝ) := by
      funext s; rw [real_inner_self_eq_norm_sq,uc s i,one_pow]
    rw [e] at a
    have z := a.unique (hasDerivAt_const _ _)
    rw [real_inner_comm (c t i)] at z
    linarith
  have hd : ContDiff ℝ 1 (deriv c) := hc.deriv'
  have a := (d 0).inner ℝ (hasDerivAt_pi.mp (hd.differentiable (by decide) 0).hasDerivAt i)
  rw [show (fun s => ⟪c s i,deriv c s i⟫) = fun _ : ℝ => (0:ℝ) from funext eq] at a
  simpa only [c0,dc.deriv,real_inner_self_eq_norm_sq] using a.unique (hasDerivAt_const _ _)

/-- At a minimum on the product of spheres the second derivative on a unit
curve depends only on its initial velocity. The radial accelerations are
fixed, and the difference of accelerations is tangent. -/
lemma curve_dd (hF : ContDiff ℝ 2 F) (cy : Configuration Y) (m : Lowest F Y)
    (tv : Tangent Y v) {c : ℝ → Points n} (hc : ContDiff ℝ 2 c)
    (uc : ∀ t, UnitPoints (c t)) (c0 : c 0 = Y) (dc : HasDerivAt c v 0) :
    deriv (deriv (fun t => F (c t))) 0 =
      deriv (deriv (fun t => F (sphericalPath Y v t))) 0 := by
  have hr := sphere_reg Y v
  have ur (t : ℝ) : UnitPoints (sphericalPath Y v t) :=
    fun i => Circle.sphericalPath_norm Y v cy tv i t
  have dr := sphere_deriv Y v
  have e := sphere_zero Y v
  rw [(chain_dd hF hc c0 dc).deriv,(chain_dd hF hr e dr).deriv]
  apply congrArg (hessAt F Y v + ·)
  apply sub_eq_zero.mp
  rw [← map_sub]
  apply low_tangent hF cy m
  intro i
  rw [Pi.sub_apply,inner_sub_right]
  linarith only [radial_accel hc uc c0 dc i,radial_accel hr ur e dr i]

end Sphere.Proofs.M582Work
