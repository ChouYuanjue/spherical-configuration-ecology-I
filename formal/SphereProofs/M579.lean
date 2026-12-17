import SphereTasks.Part1B
import SphereTasks.Part3
import SphereTasks.Part5
import Mathlib.Tactic.Linarith

namespace Sphere.Proofs
open Sphere.Tasks
open Filter
open scoped Topology

theorem verifiedM579 (hM122 : M122) (hM351 : M351) (hM578 : M578) : M579 := by
  have path : smallPath (fun _ => 0) := by
    refine ⟨Eventually.of_forall (fun _ => le_rfl), ?_⟩
    simp
  have hj : jointQ < 1/3 := by
    unfold jointQ
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 17 by norm_num)]
  filter_upwards [hM578 _ path, self_mem_nhdsWithin, nhdsWithin_le_nhds
    (gt_mem_nhds (sub_pos.mpr hj))] with ε hmin hε hsmall
  let q : ℝ := 1/3-ε
  have hq : jointQ ≤ q := by
    change ε < 1/3 - jointQ at hsmall
    dsimp [q]
    linarith
  have hq' : q ≤ 1/3 := sub_le_self _ (le_of_lt hε)
  obtain ⟨⟨Z, hZ⟩, hchar, _⟩ := hmin
  have hframe := (hM351.1 q hq hq').2 Z ((hchar Z).mp hZ) |>.2.2
  have hval : moment Z 2 = 20/3 + boundZ q := by
    rw [(hM122 8 Z hZ.1.1.2).2, hframe]
    norm_num
  have hpow : thresholdPot 0 = fun t => t^2 := by funext t; simp [thresholdPot]
  have compare (X : Points 8) (hX : centerCap q X) : moment Z 2 ≤ moment X 2 := by
    have hc := hZ.2 X hX
    rw [hpow] at hc
    exact hc
  refine ⟨⟨Z, hZ.1, hval⟩, ?_⟩
  intro X hX
  refine ⟨hval.ge.trans (compare X hX), ?_⟩
  constructor
  · intro he
    apply (hchar X).mp
    refine ⟨hX, ?_⟩
    intro Y hY
    rw [hpow]
    exact he.le.trans (hval.ge.trans (compare Y hY))
  · intro ha
    have hc := ((hchar X).mpr ha).2 Z hZ.1
    rw [hpow] at hc
    exact (le_antisymm hc (compare X hX)).trans hval

end Sphere.Proofs
