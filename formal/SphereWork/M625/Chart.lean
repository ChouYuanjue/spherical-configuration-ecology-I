/-
Adapted for M625 by @inertia42 from the author's M618 (PR #834).
Source at 7332da86fa5c0746ad774e0751fe37cf3533492d, formal/SphereWork/M618/Recovery.lean
https://github.com/Phat-137/spherical-configuration-ecology-I/pull/834
CC BY-NC 4.0, see LICENSE and NOTICE.md. Generalize the unit-vector and configuration calculations to arbitrary base points.
The chart analyticity and derivative calculations are adapted from StableEnergy.lean and Ray.lean in that source.
-/
import SphereWork.M625.Model
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! # Stereographic coordinates and the full critical-stable slice -/

namespace Sphere.Proofs.M625
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section


def normal (X u : V) : V := fun i =>
  (1+‖u i‖^2)⁻¹ • ((1-‖u i‖^2) • X i + (2:ℝ) • u i)

theorem normal_zero (X : V) : normal X 0 = X := by funext i; simp [normal]

theorem normal_unit {X u : V} (hx : UnitPoints X) (hu : Tangent X u) :
    UnitPoints (normal X u) := by
  intro i
  have hn : ‖(1-‖u i‖^2) • X i + (2:ℝ) • u i‖ = 1+‖u i‖^2 := by
    apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,hu i,
      norm_smul,norm_smul,hx,Real.norm_eq_abs,Real.norm_eq_abs]
    rw [mul_one,sq_abs,mul_pow,sq_abs]
    ring
  unfold normal
  rw [norm_smul,hn,norm_inv,Real.norm_eq_abs,abs_of_pos (by positivity),inv_mul_cancel₀ (by positivity)]

theorem normal_analytic (X u : V) : AnalyticAt ℝ (normal X) u := by
  refine AnalyticAt.pi (f := fun i v => normal X v i) (fun i => ?_)
  have a : AnalyticAt ℝ (fun v : V => v i) u := (pointCLM i).analyticAt _
  have d : AnalyticAt ℝ (fun v : V => ‖v i‖^2) u := by
    simpa only [real_inner_self_eq_norm_sq] using dot_analytic a a
  have hp : AnalyticAt ℝ (fun v : V => 1+‖v i‖^2) u := analyticAt_const.add d
  have hn : AnalyticAt ℝ (fun v : V => 1-‖v i‖^2) u := analyticAt_const.sub d
  exact (hp.inv (by dsimp; positivity)).smul
    ((hn.smul (analyticAt_const (v := X i))).add ((analyticAt_const (v := (2 : ℝ))).smul a))

theorem normal_velocity (X v : V) (i : I) :
    HasDerivAt (fun t : ℝ => normal X (t • v) i) ((2:ℝ) • v i) 0 := by
  let u := fun t : ℝ => t • v i
  have hu : u 0 = 0 := zero_smul _ _
  have du : HasDerivAt u (v i) 0 := by simpa using (hasDerivAt_id' (0:ℝ)).smul_const (v i)
  have dn : HasDerivAt (fun t => ‖u t‖^2) 0 0 := by simpa [hu] using du.norm_sq
  have dv := ((dn.const_add 1).inv (by simp [hu])).smul
    (((dn.const_sub 1).smul_const (X i)).add (du.const_smul (2:ℝ)))
  simp only [Pi.inv_apply,hu,norm_zero,zero_pow (by decide : 2 ≠ 0),add_zero,zero_div,
    neg_zero,zero_smul,zero_add,inv_one,one_smul] at dv
  exact dv

theorem config_near {A : Type} [TopologicalSpace A] {x : A} {F : A → V}
    (hc : Configuration (F x)) (ht : ContinuousAt F x)
    (hu : ∀ y, UnitPoints (F y)) : ∀ᶠ y in 𝓝 x, Configuration (F y) := by
  have h (i j : I) : ∀ᶠ y in 𝓝 x, i ≠ j → F y i ≠ F y j := by
    by_cases he : i = j
    · exact Eventually.of_forall fun _ h => (h he).elim
    have hj (k : I) : ContinuousAt (fun y => F y k) x :=
      (continuous_apply k).continuousAt.comp ht
    exact ((hj i).ne_iff_eventually_ne (hj j) |>.mp (hc.1.ne he)).mono fun _ hn _ => hn
  filter_upwards [eventually_all.mpr fun i => eventually_all.mpr (h i)] with y hy
  exact ⟨fun i j e => Classical.byContradiction fun hi => hy i j hi e,hu y⟩

abbrev Slice := Plane × S

def displacement (x : Slice) : V := criticalMode x.1 + x.2.val

def chart (x : Slice) : V := pentChart x.1 x.2.val

theorem chart_normal (x : Slice) : chart x = normal bipyramid (displacement x) := rfl

theorem chart_zero : chart 0 = bipyramid := by
  rw [chart_normal]
  simp [displacement,mode_zero,normal_zero]

theorem displacement_tangent (x : Slice) : Tangent bipyramid (displacement x) := by
  have hw : inStableBlock x.2.val := x.2.property
  intro i
  simp [displacement,inner_add_right,mode_tangent x.1 i,hw.1.1 i]

theorem chart_unit (x : Slice) : UnitPoints (chart x) :=
  normal_unit unit_P (displacement_tangent x)

theorem chart_analytic (x : Slice) : AnalyticAt ℝ chart x := by
  have hm : AnalyticAt ℝ (fun y : Slice => criticalMode y.1) x := by
    rw [show (fun y : Slice => criticalMode y.1) =
      fun y => y.1.1 • criticalMode (1,0) + y.1.2 • criticalMode (0,1) from
        funext fun _ => mode_linear _]
    exact ((analyticAt_fst.comp analyticAt_fst).smul analyticAt_const).add
      ((analyticAt_snd.comp analyticAt_fst).smul analyticAt_const)
  have hd : AnalyticAt ℝ displacement x :=
    hm.add ((stable.subtypeL.analyticAt _).comp analyticAt_snd)
  exact (normal_analytic _ _).comp hd

theorem chart_velocity (x d : Slice) (i : I) :
    HasDerivAt (fun t : ℝ => chart (x + t • d) i) (fderiv ℝ chart x d i) 0 := by
  let u := fun t : ℝ => x+t • d
  have hu : HasDerivAt u d 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const d).const_add x
  have hd : HasFDerivAt chart (fderiv ℝ chart x) (u 0) := by
    rw [show u 0 = x by simp [u]]
    exact (chart_analytic x).differentiableAt.hasFDerivAt
  exact (pointCLM i).hasFDerivAt.comp_hasDerivAt 0 (hd.comp_hasDerivAt 0 hu)

theorem chart_linearization (d : Slice) : fderiv ℝ chart 0 d = (2:ℝ) • displacement d := by
  funext i
  have h := chart_velocity 0 d i
  have he (t : ℝ) : chart (0 + t • d) = normal bipyramid (t • displacement d) := by
    rw [zero_add,chart_normal]
    simp [displacement,mode_smul,smul_add]
  simp only [he] at h
  exact h.unique (normal_velocity _ _ _)

end
end Sphere.Proofs.M625
