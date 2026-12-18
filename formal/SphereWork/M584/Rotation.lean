import SphereWork.M584.Line

noncomputable section
namespace Sphere.Proofs.M584Work
open Sphere.Tasks Filter Metric Set
open scoped RealInnerProductSpace BigOperators Topology NNReal

variable {n : ℕ} {X : Points n} {f : ℝ → ℝ}

lemma critical (hf : ContDiff ℝ 3 f) (hm : Minimum (dot f) X) {v : Points n}
    (t : Tangent X v) : firstVar f X v = 0 := by
  obtain ⟨hc,hder,_⟩ := circle_variation n f X v (hf.of_le (by decide)).contDiffOn hm.1 t
  have minimum : IsLocalMin (fun s => Energy (dot f) (sphericalPath X v s)) (0:ℝ) := by
    filter_upwards [hc] with s hs
    have e : sphericalPath X v 0 = X := by funext i; simp [sphericalPath]
    rw [e]
    exact hm.2 _ hs
  exact minimum.hasDerivAt_eq_zero hder

/- Subtract the second-order motion produced by rotating a moving path.
    Its remaining acceleration is tangent and pairs with the first variation. -/
set_option maxHeartbeats 640000 in
lemma second_rotation (hf : ContDiff ℝ 3 f) (hm : Minimum (dot f) X)
    (w v : Points n) (A : skew) (e : ∀ i, v i = w i + A.val (X i)) :
    secondVar f X v = secondVar f X w := by
  let d : Points n := fun i =>
    (‖w i‖^2 - ‖v i‖^2) • X i - 2 • A.val (w i) - A.val (A.val (X i))
  have sk := A.property
  have td : Tangent X d := by
    intro i
    simp only [d,inner_sub_right,real_inner_smul_right,two_smul,inner_add_right,
      real_inner_self_eq_norm_sq,hm.1.2,e i,norm_add_sq_real]
    have k := sk (X i) (A.val (X i))
    rw [real_inner_self_eq_norm_sq] at k
    linarith [sk (X i) (w i),real_inner_comm (w i) (A.val (X i))]
  have ed (i j) : edgeD X v i j = edgeD X w i j := by
    simp only [edgeD,e,inner_add_left,inner_add_right]
    linarith [sk (X i) (X j)]
  have ac (i j) : accel X v i j = accel X w i j + edgeD X d i j := by
    simp only [accel,d,edgeD,inner_sub_right,inner_sub_left,two_smul,real_inner_smul_left,
      real_inner_smul_right,inner_add_left,inner_add_right,e]
    linear_combination 2 * sk (w i) (X j) + 2 * sk (X i) (w j) +
      sk (A.val (X i)) (X j) + sk (X i) (A.val (X j))
  suffices secondVar f X v = secondVar f X w + firstVar f X d by
    rwa [critical hf hm td,add_zero] at this
  simp only [secondVar,firstVar,ed,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have k := ac i j
  unfold accel at k
  rw [k]
  ring

lemma lift_positive (hf : ContDiff ℝ 3 f) (hm : Minimum (dot f) X)
    (h : ∀ w : Points n, normalSlice X w → w ≠ 0 → 0 < secondVar f X w) :
    Nondegenerate f X := by
  intro v tv nr
  obtain ⟨A,hA⟩ := project X v
  let w : Points n := fun i => v i - A.val (X i)
  have hw : normalSlice X w := by
    refine ⟨fun i => ?_,?_⟩
    · have z := A.property (X i) (X i)
      rw [real_inner_comm (X i)] at z
      change ⟪X i,v i - A.val (X i)⟫ = 0
      rw [inner_sub_right,tv i]
      linarith
    · rintro z ⟨B,b,e⟩
      simp only [e]
      exact hA ⟨B.toContinuousLinearMap,b⟩
  have ne : w ≠ 0 := by
    intro z
    apply nr
    refine ⟨A.val.toLinearMap,A.property,fun i => ?_⟩
    exact sub_eq_zero.mp (congrFun z i)
  rw [second_rotation hf hm w v A (fun i => (sub_add_cancel _ _).symm)]
  exact h w hw ne

end Sphere.Proofs.M584Work
