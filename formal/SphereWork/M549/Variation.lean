import SphereWork.M549.LiftNondeg

noncomputable section
namespace Sphere.Proofs.M549Work
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace Topology ContDiff

/-! Work with symmetric weights on the unordered pairs, at first
without any support restriction. The multiplier term is linear in
the inner product. -/

namespace Contact
open Lift Finset

abbrev Weights := Fin 8 → Fin 8 → ℝ

def sumE (F : Weights) := ∑ i : Fin 8, ∑ j ∈ univ.filter (fun j => i < j), F i j
def accel (X v : Points 8) (i j : Fin 8) :=
   2*⟪v i,v j⟫ - ⟪X i,X j⟫ * (‖v i‖^2 + ‖v j‖^2)
def cost (f : ℝ → ℝ) (W : Weights) (X : Points 8) :=
  pairSum (fun i j t => f t + W i j*t) X

variable (f : ℝ → ℝ) (W : Weights) (X : Points 8)

def D : Points 8 →ₗ[ℝ] ℝ where
  toFun v := sumE (fun i j => (deriv f ⟪X i,X j⟫ + W i j) * edgeD X v i j)
  map_add' u v := by simp only [sumE,edgeD_add,mul_add,sum_add_distrib]
  map_smul' r v := by
    simp only [sumE,edgeD_smul,RingHom.id_apply,smul_eq_mul,mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => mul_left_comm _ _ _

def Q (v : Points 8) :=
  sumE (fun i j => iteratedDeriv 2 f ⟪X i,X j⟫ * (edgeD X v i j)^2 +
    (deriv f ⟪X i,X j⟫ + W i j) * accel X v i j)

lemma cost_eq : cost f W X =
    Energy (dot f) X + sumE (fun i j => W i j*⟪X i,X j⟫) := by
  simp only [cost,pairSum,sumE,Energy,dot,sum_add_distrib]

lemma D_eq (v : Points 8) : D f W X v =
    firstVar f X v + sumE (fun i j => W i j*edgeD X v i j) := by
  simp only [D,LinearMap.coe_mk,AddHom.coe_mk,firstVar,sumE,add_mul,sum_add_distrib]

lemma Q_eq (v : Points 8) : Q f W X v =
    secondVar f X v + sumE (fun i j => W i j*accel X v i j) := by
  simp only [Q,sumE,secondVar,accel,add_mul,← add_assoc,sum_add_distrib]

lemma D_rot (a : E) : D f W X (rot X a) = 0 := by
  simp [D_eq,firstVar_rot,sumE,edgeD_rot]

lemma Q_zero : Q f W X 0 = 0 := by simp [Q,sumE,edgeD,accel]

lemma Q_smul (r : ℝ) (u : Points 8) : Q f W X (r • u) = r^2 * Q f W X u := by
  unfold Q sumE
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  simp only [edgeD_smul,accel,Pi.smul_apply,norm_smul,Real.norm_eq_abs,
    real_inner_smul_left,real_inner_smul_right,mul_pow,sq_abs]
  ring

lemma Q_parallelogram (u v : Points 8) : Q f W X (u+v) + Q f W X (u-v) =
    2*(Q f W X u + Q f W X v) := by
  unfold Q sumE
  rw [← sum_add_distrib,← sum_add_distrib,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib,← sum_add_distrib,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  simp only [edgeD_add,edgeD_sub,accel,Pi.add_apply,Pi.sub_apply,norm_add_sq_real,
    norm_sub_sq_real,inner_add_left,inner_add_right,inner_sub_left,inner_sub_right]
  ring

def Stationary : Prop := ∀ v, Tangent X v → D f W X v = 0

variable {f W X}
lemma Q_rot (h : Stationary f W X) (uX : UnitPoints X) (u : Points 8) (a : E) :
    Q f W X (u + rot X a) = Q f W X u := by
  let b := projT X (fun i => spin a (u i))
  let c := projT X (fun i => spin a (rot X a i))
  suffices a : Q f W X (u + rot X a) =
      Q f W X u - 2 * D f W X b - D f W X c by
    rw [a,h b (projT_tangent uX _),h c (projT_tangent uX _)]
    ring
  unfold Q D
  simp only [LinearMap.coe_mk,AddHom.coe_mk,sumE]
  rw [mul_sum,← sum_sub_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum,← sum_sub_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  exact rot_term _ _ a (u i) (u j) (X i) (X j)

end Contact

end Sphere.Proofs.M549Work
