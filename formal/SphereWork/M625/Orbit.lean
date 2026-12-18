import SphereWork.M625.Decomposition
import SphereWork.M625.Permutation

/-!
# The horizontal slice is stable under the full orbit action

Projection recovers the critical and stable coordinates continuously
from the displacement, so the same slice ball works for all labels.
-/

namespace Sphere.Proofs.M625
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section


theorem modePart_displacement (x : Slice) : modePart (displacement x) = x.1 := by
  have hw : inStableBlock x.2.val := x.2.property
  have he (z : Plane) : bracket (displacement x) (criticalMode z) =
      5/2 * (x.1.1*z.1 + x.1.2*z.2) := by
    rw [← mode_dot]
    simp [displacement,bracket,inner_add_left,Finset.sum_add_distrib,hw.2 z]
  simp [modePart,he]
  apply Prod.ext <;> dsimp <;> ring

theorem displacement_in_slice (x : Slice) : inPentSlice (displacement x) := by
  refine ⟨displacement_tangent x,fun v hv => ?_⟩
  have hw : inStableBlock x.2.val := x.2.property
  have hm := mode_rot x.1 v hv
  unfold bracket at hm
  simp [displacement,inner_add_left,Finset.sum_add_distrib,hm,hw.1.2 v hv]

theorem action_slice {Q : O} {σ : Equiv.Perm I} (h : diagonalAction Q σ bipyramid = bipyramid)
    (x : Slice) : ∃ y : Slice, displacement y = diagonalAction Q σ (displacement x) ∧
      chart y = diagonalAction Q σ (chart x) := by
  let T := diagonalAction Q σ
  have hh : T.symm bipyramid = bipyramid := by
    exact (congrArg T.symm h.symm).trans (T.symm_apply_apply _)
  have hx := displacement_in_slice x
  have hs : inPentSlice (T (displacement x)) := by
    refine ⟨?_,fun v hv => ?_⟩
    · simpa only [h] using (diagonalAction_tangent (Q := Q) (σ := σ) hx.1)
    · have hr : Rotational bipyramid (T.symm v) := by
        unfold T at hh ⊢
        rw [diagonalAction_symm] at hh ⊢
        simpa only [hh] using (diagonalAction_rotational (Q := Q.symm) (σ := σ.symm) hv)
      have he := diagonalAction_inner_sum Q σ (displacement x) (T.symm v)
      rw [show diagonalAction Q σ (T.symm v) = v from T.apply_symm_apply _,hx.2 _ hr] at he
      exact he
  obtain ⟨y,hy⟩ := slice_decompose _ hs
  refine ⟨y,hy,?_⟩
  rw [chart_normal,hy,chart_normal]
  funext i
  have hi := congrFun h i
  simp only [diagonalAction_apply] at hi
  simp [T,normal,hi]

def CopiesIn (δ : ℝ) (x : Slice) : Prop :=
  ∀ a : OrbitLabel, ∃ (Q : O) (y : Slice), ‖y‖ < δ ∧ chart y = diagonalAction Q (index a) (chart x)

theorem copies_near {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ x in 𝓝 (0:Slice), CopiesIn δ x := by
  let size := fun v : V => max ‖modePart v‖ ‖v-criticalMode (modePart v)‖
  have hc : Continuous size := modePart_cont.norm.max
    (continuous_id.sub (mode_cont.comp modePart_cont)).norm
  have hs : ∀ᶠ v in 𝓝 (0:V), size v < δ :=
    (hc.tendsto 0).eventually (gt_mem_nhds (by simpa [size,modePart_zero,mode_zero] using hδ))
  obtain ⟨ε,hε,hsmall⟩ := Metric.eventually_nhds_iff.mp hs
  have hd : Continuous displacement := (mode_cont.comp continuous_fst).add
    (stable.subtypeL.continuous.comp continuous_snd)
  have h₀ : ‖displacement 0‖ < ε := by simpa [displacement,mode_zero] using hε
  filter_upwards [(hd.tendsto 0).norm.eventually (gt_mem_nhds h₀)] with x hx
  intro a
  obtain ⟨Q,hQ⟩ := index_fixes a
  obtain ⟨y,hy,hc'⟩ := action_slice hQ x
  refine ⟨Q,y,?_,hc'⟩
  have hb : size (displacement y) < δ := hsmall (by
    rw [dist_zero_right,hy,diagonalAction_norm]; exact hx)
  unfold size at hb
  rw [modePart_displacement,displacement,add_sub_cancel_left] at hb
  rw [Prod.norm_def]
  exact hb

end
end Sphere.Proofs.M625
