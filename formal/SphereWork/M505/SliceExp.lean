import SphereWork.M505.SliceLinear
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
rotation argument as the repository's M501 proof. It is proved locally here
because each task must stand independently of other deliveries. -/
noncomputable section
open Filter Metric NormedSpace
open scoped RealInnerProductSpace BigOperators Topology

namespace Sphere.Proofs.M505Work
open Sphere.Tasks

private def rotateGenerator (x : E) : E →L[ℝ] (E →L[ℝ] E) :=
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

private lemma rotate_apply (x v w : E) :
    rotateGenerator x v w = ⟪x,w⟫ • v - ⟪v,w⟫ • x := rfl

private lemma rotate_at_base {x v : E} (h : ‖x‖ = 1) (h0 : ⟪x,v⟫ = 0) :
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

def sliceMap {n : ℕ} (X : Points n) (v : fixedSpace X) : Points n :=
  onSlice X v.val

private def coordGen {n : ℕ} (X : Points n) (i : Fin n) :
    fixedSpace X →L[ℝ] (E →L[ℝ] E) :=
  (rotateGenerator (X i)).comp
    ((ContinuousLinearMap.proj i).comp (fixedSpace X).subtypeL)

private lemma slice_exp {n : ℕ} {X : Points n} (hX : Configuration X)
    (v : fixedSpace X) (i : Fin n) :
    sliceMap X v i = exp (coordGen X i v) (X i) := by
  have ht : fixedSlice X v.val := v.property
  symm
  simpa only [sliceMap,onSlice,sphericalPath,one_mul,coordGen,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply,Submodule.subtypeL_apply] using
    (exponential_formula (hX.2 i) (ht.1.1 i))

theorem slice_smooth {n : ℕ} {X : Points n} (hX : Configuration X) :
    ContDiff ℝ 1 (sliceMap X) := by
  rw [contDiff_iff_contDiffAt]
  intro v
  apply contDiffAt_pi.mpr
  intro i
  simp_rw [slice_exp hX]
  exact (((exp_analytic (𝕂 := ℝ) _).contDiffAt.comp v
    (coordGen X i).contDiff.contDiffAt).clm_apply contDiffAt_const)

theorem slice_zero {n : ℕ} (X : Points n) : sliceMap X 0 = X := by
  funext i
  simp [sliceMap,onSlice,sphericalPath]

theorem slice_strict {n : ℕ} {X : Points n} (hX : Configuration X) :
    HasStrictFDerivAt (sliceMap X) (fixedSpace X).subtypeL 0 := by
  have reg := (slice_smooth hX).contDiffAt (x:= (0 : fixedSpace X))
  have dif := reg.differentiableAt one_ne_zero
  have derivative : fderiv ℝ (sliceMap X) 0 = (fixedSpace X).subtypeL := by
    apply ContinuousLinearMap.ext
    intro v
    funext i
    have hl : HasDerivAt (fun t : ℝ => t • v) v 0 := by
      simpa using (hasDerivAt_id' (0:ℝ)).smul_const v
    have d := hasDerivAt_pi.mp
      (dif.hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)) i
    have hcoord : coordGen X i v (X i) = v.val i := by
      have ht : fixedSlice X v.val := v.property
      exact rotate_at_base (hX.2 i) (ht.1.1 i)
    have d' := (hasDerivAt_exp_smul_const (coordGen X i v) (0:ℝ)).clm_apply
      (hasDerivAt_const (0:ℝ) (X i))
    rw [zero_smul ℝ (coordGen X i v),exp_zero,one_mul,hcoord,map_zero,add_zero] at d'
    apply d.unique
    have hEq (t : ℝ) : sliceMap X (t • v) i = exp (t • coordGen X i v) (X i) := by
      rw [slice_exp hX,map_smul]
    change HasDerivAt (fun t : ℝ => sliceMap X (t • v) i) (v.val i) 0
    simp_rw [hEq]
    exact d'
  exact reg.hasStrictFDerivAt (derivative ▸ dif.hasFDerivAt) one_ne_zero

theorem shape_lipschitz {n : ℕ} : LipschitzWith 1 (shape : Points n → ShapeSpace n) := by
  apply LipschitzWith.of_dist_le_mul
  intro X Y
  simp only [NNReal.coe_one,one_mul]
  apply (shape_dist_le_iff X Y dist_nonneg).mpr
  refine ⟨LinearIsometryEquiv.refl ℝ E, Equiv.refl _, ?_⟩
  intro i
  have h := (dist_pi_le_iff (dist_nonneg : 0 ≤ dist X Y)).mp (le_refl _) i
  change ‖X i - Y i‖ ≤ dist X Y
  simpa only [dist_eq_norm] using h

end Sphere.Proofs.M505Work
