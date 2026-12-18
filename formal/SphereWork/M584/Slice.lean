/- Adapted from SphereWork/M506/Slice.lean by @inertia42 (PR #836),
   ae039b8a5a4fabc004d83bf3fca207febf52f6cb, CC BY-NC 4.0. -/
/- Normal slice regularity and the metric projection, from SliceExp.lean.
   Adapted from SphereWork/M505/ by @qq290637843 (PR #811),
   153f82e21820a962d031f0a10b03593914427b90, CC BY-NC 4.0. -/
import SphereWork.M584.Linear
import SphereWork.M584.Exponential

noncomputable section
open Filter Metric NormedSpace
open scoped RealInnerProductSpace BigOperators Topology
namespace Sphere.Proofs.M584Work
open Sphere.Tasks

def sliceMap {n : ℕ} (X : Points n) (v : sectionSpace X) : Points n :=
  onSlice X v.val

private def coordGen {n : ℕ} (X : Points n) (i : Fin n) :
    sectionSpace X →L[ℝ] (E →L[ℝ] E) :=
  (gen (X i)).comp
    ((ContinuousLinearMap.proj i).comp (sectionSpace X).subtypeL)

private lemma slice_exp {n : ℕ} {X : Points n} (hX : Configuration X)
    (v : sectionSpace X) (i : Fin n) :
    sliceMap X v i = exp (coordGen X i v) (X i) := by
  have ht : normalSlice X v.val := v.property
  symm
  simpa only [sliceMap,onSlice,sphericalPath,one_mul,coordGen,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply,Submodule.subtypeL_apply] using
    (orbit_eq (hX.2 i) (ht.1 i))

theorem slice_smooth {n : ℕ} {X : Points n} (hX : Configuration X) :
    ContDiff ℝ 3 (sliceMap X) := by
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

end Sphere.Proofs.M584Work
