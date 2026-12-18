import SphereWork.M504.SphereExp
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.InnerProductSpace.Calculus

noncomputable section
open NormedSpace Filter
open scoped RealInnerProductSpace BigOperators Topology
namespace Sphere.Proofs.M504Work
open Sphere.Tasks

def geoPoint (x v : E) (t : ℝ) : E :=
  exp (t • rotateGenerator x v) x

def geoVel (x v : E) (t : ℝ) : E :=
  rotateGenerator x v (geoPoint x v t)

def geoAcc (x v : E) (t : ℝ) : E :=
  rotateGenerator x v (geoVel x v t)

set_option backward.isDefEq.respectTransparency false in
theorem geo_deriv (x v : E) (t : ℝ) : HasDerivAt (geoPoint x v) (geoVel x v t) t := by
  have d := (hasDerivAt_exp_smul_const' (rotateGenerator x v) t).clm_apply
    (hasDerivAt_const t x)
  have he : ((rotateGenerator x v * exp (t • rotateGenerator x v)) x +
      (exp (t • rotateGenerator x v)) 0) = geoVel x v t := by
    rw [map_zero,add_zero]
    rfl
  rw [← he]
  unfold geoPoint
  exact d

theorem geo_vel_deriv (x v : E) (t : ℝ) :
    HasDerivAt (geoVel x v) (geoAcc x v t) t := by
  exact (rotateGenerator x v).hasFDerivAt.comp_hasDerivAt t (geo_deriv x v t)

set_option backward.isDefEq.respectTransparency false in
theorem geo_zero (x v : E) : geoPoint x v 0 = x := by
  have hs : (0:ℝ) • rotateGenerator x v = (0 : E →L[ℝ] E) := by
    exact zero_smul ℝ (rotateGenerator x v)
  calc
    geoPoint x v 0 = exp (0 : E →L[ℝ] E) x :=
      congrArg (fun C : E →L[ℝ] E => exp C x) hs
    _ = x := (congrArg (fun C : E →L[ℝ] E => C x)
      (exp_zero : exp (0 : E →L[ℝ] E) = 1)).trans rfl

theorem geo_vel_zero {x v : E} (hx : ‖x‖ = 1) (hv : ⟪x,v⟫ = 0) :
    geoVel x v 0 = v := by
  rw [geoVel,geo_zero]
  exact rotate_at_base hx hv

theorem geo_acc_zero {x v : E} (hx : ‖x‖ = 1) (hv : ⟪x,v⟫ = 0) :
    geoAcc x v 0 = -(‖v‖^2) • x := by
  rw [geoAcc,geo_vel_zero hx hv,rotate_apply,hv,zero_smul,
    real_inner_self_eq_norm_sq,zero_sub,neg_smul]

theorem geo_unit {x v : E} (hx : ‖x‖ = 1) (t : ℝ) :
    ‖geoPoint x v t‖ = 1 := by
  let A : skewSpace := ⟨rotateGenerator x v,gen_skew x v⟩
  exact (exp_skew_norm (t • A) x).trans hx

def geodesic {n : ℕ} (X v : Points n) (t : ℝ) : Points n :=
  fun i => geoPoint (X i) (v i) t

theorem geodesic_zero {n : ℕ} (X v : Points n) : geodesic X v 0 = X :=
  funext fun i => geo_zero (X i) (v i)

theorem geodesic_unit {n : ℕ} {X v : Points n} (hX : UnitPoints X) (t : ℝ) :
    UnitPoints (geodesic X v t) :=
  fun i => geo_unit (hX i) t

theorem geodesic_vel {n : ℕ} {X v : Points n} (hX : UnitPoints X) (hV : Tangent X v) :
    HasDerivAt (geodesic X v) v 0 :=
  hasDerivAt_pi.mpr fun i => by
    simpa only [geodesic,geo_vel_zero (hX i) (hV i)] using geo_deriv (X i) (v i) 0

theorem geodesic_normal_line {n : ℕ} {X : Points n} (hX : UnitPoints X)
    (v : normalSpace X) (t : ℝ) : geodesic X v.val t = normalMap X (t • v) := by
  funext i
  rw [normalExp hX,map_smul]
  rfl

end Sphere.Proofs.M504Work
