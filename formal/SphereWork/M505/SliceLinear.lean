import SphereTasks.Part5
import Mathlib.Analysis.Normed.Module.FiniteDimension

noncomputable section
open scoped RealInnerProductSpace BigOperators
namespace Sphere.Proofs.M505Work
open Sphere.Tasks

def fixedSpace {n : ℕ} (X : Points n) : Submodule ℝ (Points n) where
  carrier := {v | fixedSlice X v}
  zero_mem' := by
    refine ⟨⟨fun i => by simp, fun w _ => by simp⟩, ?_⟩
    intro Q σ h i
    simp
  add_mem' := by
    intro v w hv hw
    change fixedSlice X v at hv
    change fixedSlice X w at hw
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro i
      simp [Pi.add_apply,inner_add_right,hv.1.1 i,hw.1.1 i]
    · intro t hr
      simp [Pi.add_apply,inner_add_left,Finset.sum_add_distrib,hv.1.2 t hr,hw.1.2 t hr]
    · intro Q σ h i
      simp [Pi.add_apply,hv.2 Q σ h i,hw.2 Q σ h i,map_add]
  smul_mem' := by
    intro a v hv
    change fixedSlice X v at hv
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro i
      simp [Pi.smul_apply,real_inner_smul_right,hv.1.1 i]
    · intro w hw
      simp [Pi.smul_apply,real_inner_smul_left,← Finset.mul_sum,hv.1.2 w hw]
    · intro Q σ h i
      simp [Pi.smul_apply,hv.2 Q σ h i,map_smul]

theorem fixedSpace_closed {n : ℕ} (X : Points n) : IsClosed (fixedSpace X : Set (Points n)) :=
  (fixedSpace X).closed_of_finiteDimensional

private lemma eq_zero_of_normal_rotational {n : ℕ} {X v : Points n}
    (h : normalSlice X v) (hr : Rotational X v) : v = 0 := by
  have hs : ∑ j : Fin n, ‖v j‖^2 = 0 := by
    simpa only [real_inner_self_eq_norm_sq] using h.2 v hr
  funext i
  have h0 : ‖v i‖^2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg ‖v j‖)).mp hs i (Finset.mem_univ i)
  exact norm_eq_zero.mp (by nlinarith)

def edgeLinear {n : ℕ} (X : Points n) :
    fixedSpace X →ₗ[ℝ] (Fin n → Fin n → ℝ) where
  toFun v := fun i j => edgeD X v.val i j
  map_add' := by
    intro v w
    ext i j
    simp [edgeD,inner_add_left,inner_add_right]
    ring
  map_smul' := by
    intro c v
    ext i j
    simp [edgeD,real_inner_smul_left,real_inner_smul_right]
    ring

theorem edgeLinear_injective {n : ℕ} {X : Points n} (h129 : M129)
    (hX : Configuration X) (hR : FullRank X) : Function.Injective (edgeLinear X) := by
  apply LinearMap.ker_eq_bot.mp
  apply le_antisymm _ bot_le
  intro v hv
  have he : edgeLinear X v = 0 := LinearMap.mem_ker.mp hv
  have hmem : fixedSlice X v.val := v.property
  have hr : Rotational X v.val :=
    (h129 n X v.val hX hR hmem.1.1).mp (fun i j _ => congrFun (congrFun he i) j)
  change v = 0
  apply Subtype.ext
  exact eq_zero_of_normal_rotational hmem.1 hr

end Sphere.Proofs.M505Work
