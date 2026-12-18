/-
Adapted for M625 by @inertia42 from the author's M624 (PR #847).
Source at f5edba43636fdfc01f2112b239112d0ee94006fa, formal/SphereWork/M624/Alignment.lean
https://github.com/Phat-137/spherical-configuration-ecology-I/pull/847
CC BY-NC 4.0, see LICENSE and NOTICE.md. Use the exponential construction for the ambient chart and tangent arcs.
-/
/-
Adapted by @inertia42 from @ChouYuanjue's M616 (PR #780) in this project,
formal/SphereProofs/M616.lean at 49a0b18657115d659975d253bac5a0cf8c05683c.
https://github.com/Phat-137/spherical-configuration-ecology-I/pull/780
CC BY-NC 4.0, see LICENSE and NOTICE.md in the repository root.
This file keeps the compactness, orbit alignment and distance lemmas.
The great-circle calculations adapted in M616 from M125/M126 are omitted.
-/
import SphereWork.M625.Decomposition
import SphereWork.M625.Variation
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# The augmented chart

Adjoining rotations and one normal variable per point gives a map onto
a neighborhood in the ambient vector space.
-/

namespace Sphere.Proofs.M625
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section


def turnBy (A : Skew) : O := by
  have hB : star A.val = -A.val := by
    rw [ContinuousLinearMap.star_eq_adjoint]
    apply ContinuousLinearMap.ext
    intro x
    apply ext_inner_right ℝ
    intro y
    simp only [ContinuousLinearMap.adjoint_inner_left,neg_apply,inner_neg_left]
    linarith only [skew_eq A x y]
  let : NormedAlgebra ℚ (E →L[ℝ] E) := NormedAlgebra.restrictScalars ℚ ℝ _
  have hu : NormedSpace.exp A.val ∈ unitary (E →L[ℝ] E) :=
    NormedSpace.exp_mem_unitary_of_mem_skewAdjoint (skewAdjoint.mem_iff.mpr hB)
  exact Unitary.linearIsometryEquiv ⟨_,hu⟩

theorem turnBy_apply (A : Skew) (u : E) : turnBy A u = NormedSpace.exp A.val u := rfl

theorem turnBy_zero (u : E) : turnBy 0 u = u := by
  change NormedSpace.exp (0 : E →L[ℝ] E) u = u
  rw [NormedSpace.exp_zero]
  rfl

abbrev Frame := Slice × Skew × (I → ℝ)

def center (x : Slice) : Frame := (x,0,0)

def augment (y : Frame) : V := fun i =>
  (1+y.2.2 i) • turnBy y.2.1 (chart y.1 i)

theorem augment_center (x : Slice) : augment (center x) = chart x := by
  funext i
  simp [augment,center,turnBy_zero]

theorem augment_zero : augment 0 = bipyramid := (augment_center 0).trans chart_zero

theorem turnBy_analytic {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {x : A} {U : A → Skew} {v : A → E}
    (hu : AnalyticAt ℝ U x) (hv : AnalyticAt ℝ v x) :
    AnalyticAt ℝ (fun t => turnBy (U t) (v t)) x := by
  have hu' : AnalyticAt ℝ (fun t => (U t).val) x := by
    let L : Skew →L[ℝ] E →L[ℝ] E := skew.subtypeL
    exact (L.analyticAt (U x)).comp hu
  have ha : AnalyticAt ℝ (fun t => NormedSpace.exp (U t).val) x :=
    (NormedSpace.exp_analytic _).comp hu'
  let B : (E →L[ℝ] E) →L[ℝ] E →L[ℝ] E := ContinuousLinearMap.id ℝ _
  exact (B.analyticAt_bilinear _).comp (ha.prod hv)

theorem augment_analytic (y : Frame) : AnalyticAt ℝ augment y := by
  refine AnalyticAt.pi (f := fun i z => augment z i) (fun i => ?_)
  have h₁ : AnalyticAt ℝ (fun z : Frame => z.2.2 i) y :=
    ((ContinuousLinearMap.proj i : (I → ℝ) →L[ℝ] ℝ).analyticAt _).comp
      (analyticAt_snd.comp analyticAt_snd)
  have h₂ : AnalyticAt ℝ (fun z : Frame => chart z.1 i) y :=
    ((pointCLM i).analyticAt _).comp ((chart_analytic _).comp analyticAt_fst)
  exact (analyticAt_const.add h₁).smul
    (turnBy_analytic (analyticAt_fst.comp analyticAt_snd) h₂)

def tilted (x d : Slice) (A : Skew) (t : ℝ) : V :=
  fun i => turnBy (t • A) (chart (x+t • d) i)

def velocity (x d : Slice) (A : Skew) := fderiv ℝ chart x d + rotateD (chart x) A

theorem tilted_zero (x d : Slice) (A : Skew) : tilted x d A 0 = chart x := by
  funext i
  simp [tilted,turnBy_zero]

set_option maxHeartbeats 400000 in
theorem tilted_arc (x d : Slice) (A : Skew) :
    Arc (chart x) (velocity x d A) (tilted x d A) := by
  refine ⟨tilted_zero _ _ _,fun t i => ?_,fun i => ?_,fun i => ?_⟩
  · unfold tilted
    rw [LinearIsometryEquiv.norm_map,chart_unit _ i]
  · let : IsBoundedSMul ℝ Skew := @NormedSpace.toIsBoundedSMul ℝ Skew _ _ _
    have hu : AnalyticAt ℝ (fun t : ℝ => t • A) 0 := analyticAt_id.smul analyticAt_const
    have hv : AnalyticAt ℝ (fun t : ℝ => x+t • d) 0 :=
      analyticAt_const.add (analyticAt_id.smul analyticAt_const)
    exact turnBy_analytic hu (((pointCLM i).analyticAt _).comp ((chart_analytic _).comp hv))
  · have hex : NormedSpace.exp ((0 : ℝ) • A.val) = 1 := by
      rw [zero_smul ℝ A.val,NormedSpace.exp_zero]
    have he : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • A.val)) A.val 0 := by
      have h := hasDerivAt_exp_smul_const A.val (0 : ℝ)
      rw [hex,one_mul] at h
      exact h
    have h := he.clm_apply (chart_velocity x d i)
    rw [hex,zero_smul ℝ d,add_zero,add_comm] at h
    exact h

theorem line_derivative {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    {G : U → V} {x : U} (ha : AnalyticAt ℝ G x) (v : U) (i : I) :
    HasDerivAt (fun t : ℝ => G (x+t • v) i) (fderiv ℝ G x v i) 0 := by
  let p := fun t : ℝ => x + t • v
  have hp : HasDerivAt p v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x
  have hd : HasFDerivAt G (fderiv ℝ G x) (p 0) := by
    rw [show p 0 = x by simp [p]]
    exact ha.differentiableAt.hasFDerivAt
  exact (pointCLM i).hasFDerivAt.comp_hasDerivAt 0 (hd.comp_hasDerivAt 0 hp)

set_option maxHeartbeats 400000 in
theorem augment_derivative (x : Slice) (v : Frame) (i : I) :
    fderiv ℝ augment (center x) v i =
      v.2.2 i • chart x i + velocity x v.1 v.2.1 i := by
  have hd := line_derivative (augment_analytic (center x)) v i
  have he : (fun t : ℝ => augment (center x + t • v) i) =
      fun t => (1+t*v.2.2 i) • tilted x v.1 v.2.1 t i := by
    funext t
    simp [augment,center,tilted]
  rw [he] at hd
  have hh := (((hasDerivAt_id' (0:ℝ)).mul_const (v.2.2 i)).const_add 1).smul
    ((tilted_arc x v.1 v.2.1).velocity i)
  simp only [tilted_zero,one_mul,zero_mul,add_zero,one_smul] at hh
  rw [add_comm]
  exact hd.unique hh

end
end Sphere.Proofs.M625
