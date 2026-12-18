import SphereWork.M574.CubeRepAlg
import Mathlib.Analysis.Calculus.ContDiff.WithLp

noncomputable section
open scoped BigOperators RealInnerProductSpace Topology NNReal
open Filter Set Sphere
namespace Sphere.Work.M574
namespace ParityAlg
open Sphere.Tasks

lemma contDiff_parityMean (k : Fin 2) (a : Fin 3) :
    ContDiff ℝ 2 (fun X : Points 8 => parityMean X k a) := by
  unfold parityMean
  apply ContDiff.sum
  intro j _
  have h1 : ContDiff ℝ 2 (fun X : Points 8 => ringShift X k j) := by
    unfold ringShift
    exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 8 => E)
      ⟨4 * k.val + j.val, by omega⟩).contDiff
  have h2 : ContDiff ℝ 2 (fun x : E => x a) :=
    contDiff_piLp_apply 2 (𝕜 := ℝ) (n := 2) (i := a)
  have hcoord : ContDiff ℝ 2 (fun X : Points 8 => ringShift X k j a) := by
    simpa only [Function.comp_def] using h2.comp h1
  exact contDiff_const.mul hcoord

lemma contDiff_parityDen (k : Fin 2) :
    ContDiff ℝ 2 (fun X : Points 8 => parityDen X k) := by
  unfold parityDen
  apply ContDiff.sum
  intro b _
  exact (contDiff_parityMean k b).pow 2

lemma contDiffAt_paritySq (X : Points 8) (k : Fin 2) (a : Fin 3)
    (h : parityDen X k ≠ 0) :
    ContDiffAt ℝ 2 (fun Y : Points 8 => paritySq Y k a) X := by
  have hnum : ContDiffAt ℝ 2 (fun Y : Points 8 => (parityMean Y k a) ^ 2) X :=
    (contDiff_parityMean k a).contDiffAt.pow 2
  have hden : ContDiffAt ℝ 2 (fun Y : Points 8 => parityDen Y k) X :=
    (contDiff_parityDen k).contDiffAt
  have hdiv : ContDiffAt ℝ 2
      (fun Y : Points 8 => (parityMean Y k a) ^ 2 / parityDen Y k) X :=
    hnum.div hden h
  simpa only [paritySq_eq] using hdiv

lemma parityDen_ne_zero_of_dist {X : Points 8} {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1 / 10)
    (h : dist X cubeRep < r) (k : Fin 2) : parityDen X k ≠ 0 :=
  ne_of_gt (parityDen_pos_of_nearCube hr hr' h k)

lemma contDiffAt_sqrt_paritySq {X : Points 8} {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1 / 10)
    (hdist : dist X cubeRep < r) (k : Fin 2) (a : Fin 3) :
    ContDiffAt ℝ 2 (fun Y : Points 8 => Real.sqrt (paritySq Y k a)) X := by
  have hden : parityDen X k ≠ 0 := parityDen_ne_zero_of_dist hr hr' hdist k
  have hpos : paritySq X k a ≠ 0 :=
    ne_of_gt (paritySq_pos_of_nearCube hr hr' hdist k a)
  exact (contDiffAt_paritySq X k a hden).sqrt hpos

lemma contDiffAt_parityProjection {X : Points 8} {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1 / 10)
    (hdist : dist X cubeRep < r) : ContDiffAt ℝ 2 parityProjection X := by
  rw [contDiffAt_pi]
  intro i
  rw [contDiffAt_piLp]
  intro a
  let k : Fin 2 := if i.val < 4 then 0 else 1
  have hfun : (fun Y : Points 8 => parityProjection Y i a) =
      fun Y => cubeSigns i a * Real.sqrt (paritySq Y k a) := by
    funext Y
    rw [parityProjection_apply]
  rw [hfun]
  exact contDiffAt_const.mul (contDiffAt_sqrt_paritySq hr hr' hdist k a)

lemma contDiffOn_parityProjection :
    ContDiffOn ℝ 2 parityProjection (Metric.ball cubeRep (1 / 10)) := by
  intro X hX
  have hdist : dist X cubeRep < 1 / 10 := by simpa [Metric.mem_ball] using hX
  exact (contDiffAt_parityProjection (by norm_num) le_rfl hdist).contDiffWithinAt

lemma contDiffOn_paritySq_component (k : Fin 2) (a : Fin 3) :
    ContDiffOn ℝ 2 (fun X : Points 8 => paritySq X k a) (Metric.ball cubeRep (1 / 10)) := by
  intro X hX
  have hdist : dist X cubeRep < 1 / 10 := by simpa [Metric.mem_ball] using hX
  have hden := parityDen_ne_zero_of_dist (X:=X) (r:=1/10) (by norm_num) le_rfl hdist k
  exact (contDiffAt_paritySq X k a hden).contDiffWithinAt

lemma contDiffOn_cubeA : ContDiffOn ℝ 2 cubeA (Metric.ball cubeRep (1 / 10)) := by
  rw [contDiffOn_pi]
  intro a
  have h0 := contDiffOn_paritySq_component 0 a
  have h1 := contDiffOn_paritySq_component 1 a
  have hc : ContDiffOn ℝ 2 (fun _ : Points 8 => (2 / 3 : ℝ)) (Metric.ball cubeRep (1 / 10)) :=
    contDiffOn_const
  simpa [cubeA] using (h0.add h1).sub hc

lemma contDiffOn_cubeD : ContDiffOn ℝ 2 cubeD (Metric.ball cubeRep (1 / 10)) := by
  rw [contDiffOn_pi]
  intro a
  have h0 := contDiffOn_paritySq_component 0 a
  have h1 := contDiffOn_paritySq_component 1 a
  simpa [cubeD] using h0.sub h1

lemma closedBall_subset_ball :
    Metric.closedBall cubeRep (1 / 20 : ℝ) ⊆ Metric.ball cubeRep (1 / 10) := by
  intro X hX
  rw [Metric.mem_closedBall] at hX
  rw [Metric.mem_ball]
  linarith

lemma exists_lipschitzOnWith_parityProjection :
    ∃ K : ℝ≥0, LipschitzOnWith K parityProjection (Metric.closedBall cubeRep (1 / 20)) := by
  have hcd : ContDiffOn ℝ 2 parityProjection (Metric.closedBall cubeRep (1 / 20)) :=
    contDiffOn_parityProjection.mono closedBall_subset_ball
  obtain ⟨K, hK⟩ := ContDiffOn.exists_lipschitzOnWith (f := parityProjection)
    (s := Metric.closedBall cubeRep (1 / 20)) hcd (by norm_num)
    (convex_closedBall _ _) (isCompact_closedBall _ _)
  exact ⟨K, hK⟩

lemma exists_lipschitzOnWith_paritySq_component (k : Fin 2) (a : Fin 3) :
    ∃ K : ℝ≥0, LipschitzOnWith K (fun X : Points 8 => paritySq X k a)
      (Metric.closedBall cubeRep (1 / 20)) := by
  have hcd : ContDiffOn ℝ 2 (fun X : Points 8 => paritySq X k a)
      (Metric.closedBall cubeRep (1 / 20)) :=
    (contDiffOn_paritySq_component k a).mono closedBall_subset_ball
  exact ContDiffOn.exists_lipschitzOnWith (f := fun X : Points 8 => paritySq X k a)
    (s := Metric.closedBall cubeRep (1 / 20)) hcd (by norm_num)
    (convex_closedBall _ _) (isCompact_closedBall _ _)

lemma exists_lipschitzOnWith_cubeA :
    ∃ K : ℝ≥0, LipschitzOnWith K cubeA (Metric.closedBall cubeRep (1 / 20)) := by
  have hcd : ContDiffOn ℝ 2 cubeA (Metric.closedBall cubeRep (1 / 20)) :=
    contDiffOn_cubeA.mono closedBall_subset_ball
  exact ContDiffOn.exists_lipschitzOnWith (f := cubeA)
    (s := Metric.closedBall cubeRep (1 / 20)) hcd (by norm_num)
    (convex_closedBall _ _) (isCompact_closedBall _ _)

lemma exists_lipschitzOnWith_cubeD :
    ∃ K : ℝ≥0, LipschitzOnWith K cubeD (Metric.closedBall cubeRep (1 / 20)) := by
  have hcd : ContDiffOn ℝ 2 cubeD (Metric.closedBall cubeRep (1 / 20)) :=
    contDiffOn_cubeD.mono closedBall_subset_ball
  exact ContDiffOn.exists_lipschitzOnWith (f := cubeD)
    (s := Metric.closedBall cubeRep (1 / 20)) hcd (by norm_num)
    (convex_closedBall _ _) (isCompact_closedBall _ _)

end ParityAlg
end Sphere.Work.M574
