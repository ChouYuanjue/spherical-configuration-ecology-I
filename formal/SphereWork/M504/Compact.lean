import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

noncomputable section
open Metric Set Filter
open scoped Topology

namespace Sphere.Proofs.M504Work

/-- If all minima of the reference function lie in an open neighborhood, all
minima of sufficiently close continuous perturbations lie in that neighborhood.
Compactness is used both for the reference gap and for uniform control. -/
theorem compact_min_stays {W Y : Type} [MetricSpace W] [Zero W] [ProperSpace W]
    [MetricSpace Y] {K V : Set Y} {x : Y} {J : W → Y → ℝ}
    (hK : IsCompact K) (hV : IsOpen V) (hx : x ∈ K)
    (hJ : Continuous (fun p : W × Y => J p.1 p.2))
    (hbase : ∀ y ∈ K, J 0 y ≤ J 0 x → y ∈ V) :
    ∀ᶠ w in 𝓝 (0 : W), ∀ y ∈ K, J w y ≤ J w x → y ∈ V := by
  have hJ0 : Continuous (J 0) := by
    exact hJ.comp (continuous_const.prodMk continuous_id)
  obtain ⟨c,hc,hgap⟩ := (hK.diff hV).exists_forall_le' hJ0.continuousOn
    (fun y hy => lt_of_not_ge (fun h => hy.2 (hbase y hy.1 h)))
  let γ := (c-J 0 x)/3
  have hγ : 0 < γ := div_pos (sub_pos.mpr hc) (by norm_num)
  let D := closedBall (0 : W) 1 ×ˢ K
  have hD : IsCompact D := (isCompact_closedBall (0:W) 1).prod hK
  obtain ⟨ε,hε,hU⟩ := Metric.uniformContinuousOn_iff.mp
    (hD.uniformContinuousOn_of_continuous hJ.continuousOn) γ hγ
  refine Metric.eventually_nhds_iff.mpr ⟨min 1 ε,lt_min zero_lt_one hε,?_⟩
  intro w hw
  have hw0 : dist w 0 ≤ 1 := hw.le.trans (min_le_left _ _)
  have hwε : dist w 0 < ε := hw.trans_le (min_le_right _ _)
  have hp (y : Y) (hy : y ∈ K) : |J w y - J 0 y| < γ := by
    have hp0 : (w,y) ∈ D := ⟨hw0,hy⟩
    have hp1 : ((0 : W),y) ∈ D := ⟨mem_closedBall_self zero_le_one,hy⟩
    have hpdist : dist (w,y) ((0 : W),y) < ε := by
      rw [Prod.dist_eq,dist_self,max_eq_left dist_nonneg]
      exact hwε
    simpa only [Real.dist_eq] using hU (w,y) hp0 (0,y) hp1 hpdist
  intro y hy hyMin
  by_contra hyV
  have hyl := hgap y ⟨hy,hyV⟩
  have hb := (abs_lt.mp (hp y hy)).1
  have ht := (abs_lt.mp (hp x hx)).2
  dsimp only [γ] at hb ht
  linarith only [hc,hyl,hyMin,hb,ht]

end Sphere.Proofs.M504Work
