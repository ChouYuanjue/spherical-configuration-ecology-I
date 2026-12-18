import SphereWork.M625.Chart
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Splitting ambient displacements into slice, rotation and normal parts

The ambient product carries a supremum norm. Orthogonal projection below
uses the finite sum of inner products, independently of this norm.
-/

namespace Sphere.Proofs.M625
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section


def skew : Submodule ℝ (E →L[ℝ] E) where
  carrier := {A | ∀ x y, ⟪A x,y⟫ + ⟪x,A y⟫ = 0}
  zero_mem' := by simp
  add_mem' := by
    intro A B ha hb x y
    simp only [add_apply,inner_add_left,inner_add_right]
    linarith only [ha x y,hb x y]
  smul_mem' := by
    intro c A ha x y
    simp only [smul_apply,real_inner_smul_left,real_inner_smul_right]
    rw [← mul_add,ha x y,mul_zero]

abbrev Skew := ↥skew

theorem skew_eq (A : Skew) (x y : E) : ⟪A.val x,y⟫ + ⟪x,A.val y⟫ = 0 :=
  A.property x y

def rotateD (X : V) : Skew →ₗ[ℝ] V where
  toFun A i := A.val (X i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem rotateD_rotational (X : V) (A : Skew) : Rotational X (rotateD X A) :=
  ⟨A.val.toLinearMap,skew_eq A,fun _ => rfl⟩

theorem rotateD_tangent (X : V) (A : Skew) : Tangent X (rotateD X A) := by
  intro i
  have h := skew_eq A (X i) (X i)
  rw [real_inner_comm (X i)] at h
  change ⟪X i,A.val (X i)⟫ = 0
  linarith

theorem bracket_definite {v : V} (h : bracket v v = 0) : v = 0 := by
  funext i
  have hn : ∀ j, 0 ≤ ⟪v j,v j⟫ := fun _ => real_inner_self_nonneg
  have hi : ⟪v i,v i⟫ ≤ bracket v v :=
    Finset.single_le_sum (fun j _ => hn j) (Finset.mem_univ _)
  rw [h,real_inner_self_eq_norm_sq] at hi
  exact norm_eq_zero.mp (by nlinarith)

def restricted (R : Submodule ℝ V) (v : V) : Module.Dual ℝ R where
  toFun w := bracket v w
  map_add' x y := by simp [bracket,inner_add_right,Finset.sum_add_distrib]
  map_smul' c x := by simp [bracket,real_inner_smul_right,Finset.mul_sum]

def pairing (R : Submodule ℝ V) : R →ₗ[ℝ] Module.Dual ℝ R where
  toFun w := restricted R w
  map_add' x y := by
    apply LinearMap.ext
    intro z
    change bracket (x.val + y.val) z.val = bracket x.val z.val + bracket y.val z.val
    simp [bracket,inner_add_left,Finset.sum_add_distrib]
  map_smul' c x := by
    apply LinearMap.ext
    intro z
    change bracket (c • x.val) z.val = c * bracket x.val z.val
    exact bracket_smul _ _ _

theorem dual_surjective {U : Type} [AddCommGroup U] [Module ℝ U]
    [FiniteDimensional ℝ U] {A : U →ₗ[ℝ] Module.Dual ℝ U}
    (hj : Function.Injective A) : Function.Surjective A := by
  have hdim : Module.finrank ℝ U = Module.finrank ℝ (Module.Dual ℝ U) :=
    Subspace.dual_finrank_eq.symm
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hj

theorem abstract_projection {U : Type} [AddCommGroup U] [Module ℝ U]
    [FiniteDimensional ℝ U] (A : U →ₗ[ℝ] Module.Dual ℝ U) (h : ∀ w, A w w = 0 → w = 0)
    (p : Module.Dual ℝ U) : ∃ w, ∀ u, A w u = p u := by
  have hj : Function.Injective A := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro w hw
    exact h w (DFunLike.congr_fun hw w)
  obtain ⟨w,hw⟩ := dual_surjective hj p
  exact ⟨w,DFunLike.congr_fun hw⟩

theorem project_to (R : Submodule ℝ V) (v : V) :
    ∃ w ∈ R, ∀ u ∈ R, bracket (v-w) u = 0 := by
  have hp : ∀ w, pairing R w w = 0 → w = 0 := by
    intro w hw
    exact Subtype.ext (bracket_definite hw)
  obtain ⟨w,hw⟩ := abstract_projection (pairing R) hp (restricted R v)
  refine ⟨w.val,w.property,fun u hu => ?_⟩
  rw [bracket_sub]
  have he : bracket w.val u = bracket v u := hw ⟨u,hu⟩
  exact sub_eq_zero.mpr he.symm

theorem slice_decompose (v : V) (hv : inPentSlice v) :
    ∃ d : Slice, displacement d = v := by
  let z := modePart v
  have hs : inStableBlock (v-criticalMode z) := by
    refine ⟨⟨fun i => ?_,fun r hr => ?_⟩,residual_mode v⟩
    · simp [inner_sub_right,hv.1 i,mode_tangent z i]
    · change bracket (v-criticalMode z) r = 0
      rw [bracket_sub,mode_rot z r hr]
      exact sub_zero _ |>.trans (hv.2 r hr)
  exact ⟨(z,⟨_,hs⟩),add_sub_cancel _ _⟩

theorem ambient_decompose (v : V) :
    ∃ (d : Slice) (A : Skew) (m : I → ℝ), ∀ i,
      v i = (2:ℝ) • displacement d i + A.val (bipyramid i) + m i • bipyramid i := by
  let m := fun i => ⟪bipyramid i,v i⟫
  let t : V := fun i => v i - m i • bipyramid i
  have ht : Tangent bipyramid t := by
    intro i
    simp [t,m,inner_sub_right,real_inner_smul_right,unit_P i]
  obtain ⟨w,⟨A,rfl⟩,horth⟩ := project_to (rotateD bipyramid).range t
  let y := t - rotateD bipyramid A
  have hs : inPentSlice ((2:ℝ)⁻¹ • y) := by
    constructor
    · intro i
      simp [y,real_inner_smul_right,inner_sub_right,ht i,rotateD_tangent bipyramid A i]
    · intro u hu
      obtain ⟨B,hB,hv⟩ := hu
      have hmem : u ∈ (rotateD bipyramid).range :=
        ⟨⟨B.toContinuousLinearMap,hB⟩,funext fun i => (hv i).symm⟩
      change bracket ((2:ℝ)⁻¹ • y) u = 0
      rw [bracket_smul,horth u hmem,mul_zero]
  obtain ⟨d,hd⟩ := slice_decompose _ hs
  refine ⟨d,A,m,fun i => ?_⟩
  rw [hd,Pi.smul_apply,smul_inv_smul₀ (by norm_num : (2:ℝ) ≠ 0)]
  change v i = (v i - m i • bipyramid i - A.val (bipyramid i)) +
    A.val (bipyramid i) + m i • bipyramid i
  rw [sub_add_cancel,sub_add_cancel]

end
end Sphere.Proofs.M625
