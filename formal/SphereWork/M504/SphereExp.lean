import SphereWork.M504.NormalLinear
import SphereTasks.Part5
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp

/-! The exponential formula for the spherical chart uses the same rank-two
rotation argument as M501 and its stand-alone derivation in M505. It is proved locally here
because each task must stand independently of other deliveries. -/
noncomputable section
open Filter Metric NormedSpace
open scoped RealInnerProductSpace BigOperators Topology

namespace Sphere.Proofs.M504Work
open Sphere.Tasks

def rotateGenerator (x : E) : E →L[ℝ] (E →L[ℝ] E) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => LinearMap.toContinuousLinearMap
        { toFun := fun w => ⟪x,w⟫ • v - ⟪v,w⟫ • x
          map_add' := by
            intro y z
            rw [inner_add_right,inner_add_right,add_smul,add_smul]
            abel
          map_smul' := by
            intro a y
            rw [real_inner_smul_right,real_inner_smul_right,RingHom.id_apply,
              mul_smul,mul_smul,smul_sub] }
      map_add' := by
        intro v w
        ext y : 1
        change ⟪x,y⟫ • (v+w) - ⟪v+w,y⟫ • x =
          (⟪x,y⟫ • v - ⟪v,y⟫ • x) + (⟪x,y⟫ • w - ⟪w,y⟫ • x)
        rw [inner_add_left,smul_add,add_smul]
        abel
      map_smul' := by
        intro a v
        ext y : 1
        change ⟪x,y⟫ • a • v - ⟪a • v,y⟫ • x = a • (⟪x,y⟫ • v - ⟪v,y⟫ • x)
        rw [real_inner_smul_left,smul_sub,mul_smul,smul_comm ⟪x,y⟫ a] }

theorem rotate_apply (x v w : E) :
    rotateGenerator x v w = ⟪x,w⟫ • v - ⟪v,w⟫ • x := rfl

theorem rotate_at_base {x v : E} (h : ‖x‖ = 1) (h0 : ⟪x,v⟫ = 0) :
    rotateGenerator x v x = v := by
  have hz : ⟪v,x⟫ = 0 := (real_inner_comm x v).trans h0
  rw [rotate_apply,real_inner_self_eq_norm_sq,h,hz]
  norm_num

private lemma exponential_formula {x v : E} (h : ‖x‖ = 1) (h0 : ⟪x,v⟫ = 0) :
    exp (rotateGenerator x v) x =
      Real.cos ‖v‖ • x + (Real.sin ‖v‖ / ‖v‖) • v := by
  by_cases hv : v = 0
  · simp [hv]
  let A := rotateGenerator x v
  have nz := norm_ne_zero_iff.mpr hv
  have Ax : A x = v := rotate_at_base h h0
  have Av : A v = -(‖v‖^2) • x := by
    change rotateGenerator x v v = _
    rw [rotate_apply,real_inner_self_eq_norm_sq,h0,zero_smul,zero_sub,neg_smul]
  let p (t : ℝ) := Real.cos (t*‖v‖) • x + (Real.sin (t*‖v‖)/‖v‖) • v
  let q (t : ℝ) := exp (t • A) x
  have dp (t : ℝ) : HasDerivAt p (A (p t)) t := by
    have dt := (hasDerivAt_id' t).mul_const ‖v‖
    have g := (dt.cos.smul_const x).add ((dt.sin.div_const ‖v‖).smul_const v)
    unfold p
    rw [map_add,map_smul,map_smul,Ax,Av,smul_smul,add_comm]
    convert g using 1
    rw [one_mul,mul_div_cancel_right₀ _ nz]
    congr 2
    field_simp
  have dq (t : ℝ) : HasDerivAt q (A (q t)) t := by
    have d := (hasDerivAt_exp_smul_const' A t).clm_apply (hasDerivAt_const t x)
    simpa only [q,map_zero,add_zero,ContinuousLinearMap.mul_def,
      ContinuousLinearMap.comp_apply] using d
  let f (t : ℝ) := ⟪q t-p t,q t-p t⟫
  have d0 (t : ℝ) : HasDerivAt f 0 t := by
    have d := (dq t).sub (dp t)
    rw [← map_sub] at d
    convert d.inner ℝ d using 1
    suffices ∀ y : E, 0 = ⟪y,A y⟫ + ⟪A y,y⟫ from this _
    intro y
    unfold A
    rw [rotate_apply,inner_sub_left,inner_sub_right,real_inner_smul_left,
      real_inner_smul_left,real_inner_smul_right,real_inner_smul_right,
      real_inner_comm v y,real_inner_comm x y]
    ring
  have ef := is_const_of_deriv_eq_zero (fun t => (d0 t).differentiableAt)
    (fun t => (d0 t).deriv) 1 0
  have q0 : q 0 = x := by
    have hz : (0:ℝ) • A = (0 : E →L[ℝ] E) := zero_smul ℝ A
    calc
      q 0 = exp (0 : E →L[ℝ] E) x := congrArg (fun B : E →L[ℝ] E => exp B x) hz
      _ = x := (congrArg (fun B : E →L[ℝ] E => B x)
        (exp_zero : exp (0 : E →L[ℝ] E) = 1)).trans rfl
  have p0 : p 0 = x := by simp [p]
  unfold f at ef
  rw [p0,q0,sub_self,inner_zero_left] at ef
  simpa only [q,p,A,one_smul,one_mul] using
    (sub_eq_zero.mp (inner_self_eq_zero.mp ef))


private lemma exp_skew_inner (A : skewSpace) (x y : E) :
    ⟪exp A.val x,exp A.val y⟫ = ⟪x,y⟫ := by
  let R (t : ℝ) := exp (t • A.val)
  have d (z : E) (t : ℝ) : HasDerivAt (fun s => R s z) (A.val (R t z)) t := by
    have hd := (hasDerivAt_exp_smul_const' A.val t).clm_apply (hasDerivAt_const t z)
    simpa only [R,map_zero,add_zero,ContinuousLinearMap.mul_def,
      ContinuousLinearMap.comp_apply] using hd
  let g (t : ℝ) := ⟪R t x,R t y⟫
  have dg (t : ℝ) : HasDerivAt g 0 t := by
    have h := (d x t).inner ℝ (d y t)
    convert h using 1
    linarith [A.property (R t x) (R t y)]
  have he := is_const_of_deriv_eq_zero (fun t => (dg t).differentiableAt)
    (fun t => (dg t).deriv) 1 0
  unfold g R at he
  rw [zero_smul ℝ A.val,one_smul ℝ A.val,exp_zero] at he
  exact he

theorem exp_skew_norm (A : skewSpace) (x : E) : ‖exp A.val x‖ = ‖x‖ := by
  have h := exp_skew_inner A x x
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at h
  nlinarith [norm_nonneg (exp A.val x),norm_nonneg x]

def expIsometry (A : skewSpace) : O :=
  (show E →ₗᵢ[ℝ] E from ⟨(exp A.val).toLinearMap,exp_skew_norm A⟩).toLinearIsometryEquiv rfl

theorem expIsometry_apply (A : skewSpace) (x : E) : expIsometry A x = exp A.val x := rfl

theorem gen_skew (x v : E) : rotateGenerator x v ∈ skewSpace := by
  intro a b
  rw [rotate_apply,rotate_apply,inner_sub_left,inner_sub_right,real_inner_smul_left,
    real_inner_smul_left,real_inner_smul_right,real_inner_smul_right,
    real_inner_comm v a,real_inner_comm x a]
  ring

def normalMap {n : ℕ} (X : Points n) (v : normalSpace X) : Points n :=
  onSlice X v.val

def normalGen {n : ℕ} (X : Points n) (i : Fin n) :
    normalSpace X →L[ℝ] (E →L[ℝ] E) :=
  (rotateGenerator (X i)).comp
    ((ContinuousLinearMap.proj i).comp (normalSpace X).subtypeL)

theorem normalExp {n : ℕ} {X : Points n} (hX : UnitPoints X)
    (v : normalSpace X) (i : Fin n) :
    normalMap X v i = exp (normalGen X i v) (X i) := by
  have ht : normalSlice X v.val := mem_normalSpace.mp v.property
  symm
  simpa only [normalMap,onSlice,sphericalPath,one_mul,normalGen,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply,Submodule.subtypeL_apply] using
    (exponential_formula (hX i) (ht.1 i))

theorem unit_normalMap {n : ℕ} {X : Points n} (hX : UnitPoints X) (v : normalSpace X) :
    UnitPoints (normalMap X v) := by
  intro i
  rw [normalExp hX]
  exact (exp_skew_norm ⟨normalGen X i v,gen_skew _ _⟩ _).trans (hX i)

theorem normal_smooth {n : ℕ} {X : Points n} (hX : UnitPoints X) :
    ContDiff ℝ ⊤ (normalMap X) := by
  rw [contDiff_iff_contDiffAt]
  intro v
  apply contDiffAt_pi.mpr
  intro i
  simp_rw [normalExp hX]
  exact (((exp_analytic (𝕂 := ℝ) _).contDiffAt.comp v
    (normalGen X i).contDiff.contDiffAt).clm_apply contDiffAt_const)

theorem normal_zero {n : ℕ} (X : Points n) : normalMap X 0 = X := by
  funext i
  simp [normalMap,onSlice,sphericalPath]

theorem normal_line_deriv {n : ℕ} {X : Points n} (hX : UnitPoints X)
    (v : normalSpace X) (i : Fin n) :
    HasDerivAt (fun t : ℝ => normalMap X (t • v) i) (v.val i) 0 := by
  have hcoord : normalGen X i v (X i) = v.val i := by
    have ht : normalSlice X v.val := mem_normalSpace.mp v.property
    exact rotate_at_base (hX i) (ht.1 i)
  have d := (hasDerivAt_exp_smul_const (normalGen X i v) (0:ℝ)).clm_apply
    (hasDerivAt_const (0:ℝ) (X i))
  rw [zero_smul ℝ (normalGen X i v),exp_zero,one_mul,hcoord,map_zero,add_zero] at d
  have hEq (t : ℝ) : normalMap X (t • v) i = exp (t • normalGen X i v) (X i) := by
    rw [normalExp hX,map_smul]
  simp_rw [hEq]
  exact d

end Sphere.Proofs.M504Work
