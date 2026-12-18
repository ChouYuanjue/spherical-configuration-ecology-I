/- Adapted from SphereWork/M582/Curve.lean and Chart.lean by @inertia42 (PR #848),
   54f91d30149a4536332a0f2c9c66ce8c55cd94b1, CC BY-NC 4.0. -/
import SphereWork.M564.Model

noncomputable section
namespace Sphere.Proofs.M564Work
open Sphere.Tasks Filter Metric Set
open scoped RealInnerProductSpace BigOperators Topology NNReal

variable {n : ℕ}

lemma sphere_zero (X v : Points n) : sphericalPath X v 0 = X :=
  funext fun i => Circle.p_zero X v i

lemma sphere_deriv (X v : Points n) : HasDerivAt (sphericalPath X v) v 0 := by
  apply hasDerivAt_pi.mpr
  intro i
  simpa only [Circle.q_zero] using Circle.hasDerivAt_sphericalPath_apply X v i 0

lemma sphere_reg (X v : Points n) : ContDiff ℝ 2 (sphericalPath X v) := by
  apply contDiff_pi.mpr
  intro i
  unfold sphericalPath
  fun_prop

variable {Y v : Points 8} {f : ℝ → ℝ}

def value (f : ℝ → ℝ) (Y : Points 8) : ℝ := Energy (dot f) Y

lemma low_tangent (hf : ContDiffOn ℝ 2 f (Iio 1)) (m : Minimum (dot f) Y)
    (t : Tangent Y v) : fderiv ℝ (value f) Y v = 0 := by
  have hm : IsLocalMin (fun s => value f (sphericalPath Y v s)) (0 : ℝ) := by
    filter_upwards [(circle_variation _ f Y v hf m.1 t).1] with s hs
    rw [sphere_zero]
    exact m.2 _ hs
  have a : ContDiffAt ℝ 2 (value f) Y := energy_reg hf m.1
  exact hm.hasDerivAt_eq_zero
    ((a.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt_of_eq
      0 (sphere_deriv Y v) (sphere_zero Y v).symm)

private lemma radial_accel {c : ℝ → Points 8}
    (hc : ContDiffAt ℝ 2 c 0) (uc : ∀ t, UnitPoints (c t)) (c0 : c 0 = Y)
    (dc : HasDerivAt c v 0) (i : Fin 8) :
    ⟪Y i,deriv (deriv c) 0 i⟫ + ‖v i‖^2 = 0 := by
  have eq : (fun s => ⟪c s i,deriv c s i⟫) =ᶠ[𝓝 (0:ℝ)] fun _ => (0:ℝ) := by
    filter_upwards [hc.eventually (by decide)] with t ht
    have d := hasDerivAt_pi.mp (ht.differentiableAt (by decide)).hasDerivAt i
    have a := d.inner ℝ d
    have e : (fun s => ⟪c s i,c s i⟫) = fun _ : ℝ => (1:ℝ) := by
      funext s; rw [real_inner_self_eq_norm_sq,uc s i,one_pow]
    rw [e] at a
    have z := a.unique (hasDerivAt_const _ _)
    rw [real_inner_comm (c t i)] at z
    linarith
  have hd : ContDiffAt ℝ 1 (deriv c) 0 := hc.derivWithin (by decide)
  have a := (hasDerivAt_pi.mp dc i).inner ℝ
    (hasDerivAt_pi.mp (hd.differentiableAt (by decide)).hasDerivAt i)
  have z := a.unique ((hasDerivAt_const _ _).congr_of_eventuallyEq eq)
  simpa only [c0,dc.deriv,real_inner_self_eq_norm_sq] using z

/-- At a constrained minimum all unit curves with the same velocity
have the second derivative specified by the spherical path formula. -/
lemma curve_dd (hf : ContDiffOn ℝ 2 f (Iio 1)) (m : Minimum (dot f) Y)
    (tv : Tangent Y v) {c : ℝ → Points 8} (hc : ContDiffAt ℝ 2 c 0)
    (uc : ∀ t, UnitPoints (c t)) (c0 : c 0 = Y) (dc : HasDerivAt c v 0) :
    deriv (deriv (fun t => value f (c t))) 0 = secondVar f Y v := by
  have hr := (sphere_reg Y v).contDiffAt (x := 0)
  have ur (t : ℝ) : UnitPoints (sphericalPath Y v t) :=
    fun i => Circle.sphericalPath_norm Y v m.1 tv i t
  have dr := sphere_deriv Y v
  have e := sphere_zero Y v
  have hF : ContDiffAt ℝ 2 (value f) Y := energy_reg hf m.1
  have a : deriv (deriv (fun t => value f (sphericalPath Y v t))) 0 = secondVar f Y v :=
    (circle_variation _ f Y v hf m.1 tv).2.2.deriv
  rw [← a,(chain_dd hF hc c0 dc).deriv,(chain_dd hF hr e dr).deriv]
  apply congrArg (hessAt (value f) Y v + ·)
  apply sub_eq_zero.mp
  rw [← map_sub]
  apply low_tangent hf m
  intro i
  rw [Pi.sub_apply,inner_sub_right]
  linarith only [radial_accel hc uc c0 dc i,radial_accel hr ur e dr i]

end Sphere.Proofs.M564Work
