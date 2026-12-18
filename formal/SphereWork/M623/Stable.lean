/-
Adapted for M623 by @inertia42 from the author's M622 (PR #852).
Source at 7a5cc2d39c88a6b812c0f5310a567fbaccf1192c, formal/SphereWork/M622/Stable.lean
https://github.com/Phat-137/spherical-configuration-ecology-I/pull/852
CC BY-NC 4.0, see LICENSE and NOTICE.md. The namespace and imports have been relocated.
-/
/-
Adapted by @inertia42 from the same author's M624, PR #847, commit
f5edba43636fdfc01f2112b239112d0ee94006fa, formal/SphereWork/M624/.
https://github.com/Phat-137/spherical-configuration-ecology-I/pull/847
CC BY-NC 4.0, see LICENSE and NOTICE.md in the repository root.
The mode identities from Mode.lean are adapted for the stable subspace and smoothness.
-/
import SphereWork.M623.Mixed
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # The stable subspace and the linear critical displacement -/

namespace Sphere.Proofs.M623
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section

abbrev Plane := ℝ × ℝ

def stable : Submodule ℝ V where
  carrier := {v | inStableBlock v}
  zero_mem' := by
    simp [inStableBlock,inPentSlice,Tangent]
  add_mem' := by
    intro x y hx hy
    change inStableBlock x at hx
    change inStableBlock y at hy
    refine ⟨⟨fun i => ?_,fun v hv => ?_⟩,fun z => ?_⟩
    · simp [inner_add_right,hx.1.1 i,hy.1.1 i]
    · simp [inner_add_left,Finset.sum_add_distrib,hx.1.2 v hv,hy.1.2 v hv]
    · simp [inner_add_left,Finset.sum_add_distrib,hx.2 z,hy.2 z]
  smul_mem' := by
    intro a x hx
    change inStableBlock x at hx
    refine ⟨⟨fun i => ?_,fun v hv => ?_⟩,fun z => ?_⟩
    · simp [real_inner_smul_right,hx.1.1 i]
    · simp [real_inner_smul_left,← Finset.mul_sum,hx.1.2 v hv]
    · simp [real_inner_smul_left,← Finset.mul_sum,hx.2 z]

abbrev S := ↥stable

theorem toV_smooth : ContDiff ℝ ∞ (fun w : S => (w : V)) :=
  stable.subtypeL.contDiff

theorem unit_P : UnitPoints bipyramid := by
  rw [bip_eq]
  intro i
  have he : ‖B i‖^2 = 1 := by
    fin_cases i <;> simp [B,norm_xyz_sq] <;> nlinarith [cs1,cs2]
  nlinarith [norm_nonneg (B i)]

theorem mode_linear (z : ℝ × ℝ) :
    criticalMode z = z.1 • criticalMode (1,0) + z.2 • criticalMode (0,1) := by
  funext i
  simp only [criticalMode,Pi.add_apply,Pi.smul_apply]
  split_ifs
  · simp
  · apply ext3 <;> simp [xyz_apply0,xyz_apply1,xyz_apply2]

theorem mode_smooth : ContDiff ℝ ∞ criticalMode := by
  rw [show criticalMode = fun z : ℝ × ℝ =>
    z.1 • criticalMode (1,0) + z.2 • criticalMode (0,1) from funext mode_linear]
  fun_prop

theorem mode_smul (a : ℝ) (z : ℝ × ℝ) :
    criticalMode (a • z) = a • criticalMode z := by
  rw [mode_linear (a • z),mode_linear z]
  simp [smul_add,smul_smul]

theorem mode_zero : criticalMode 0 = 0 := by rw [mode_linear]; simp

theorem mode_tangent (z : ℝ × ℝ) : Tangent bipyramid (criticalMode z) := by
  rw [bip_eq,cm_eq]
  intro i
  fin_cases i <;> simp [B,inner_xyz]


end
end Sphere.Proofs.M623
