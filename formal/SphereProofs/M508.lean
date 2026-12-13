import SphereTasks.Part5
import Mathlib.Topology.Sequences

namespace Sphere.Proofs
open Sphere.Tasks Filter Set
open scoped Topology

private theorem extend_subseq {E : Type*} [PseudoMetricSpace E] (v : ℕ → E) (w : E)
    (φ : ℕ → ℕ) (hφ : StrictMono φ) (hv : Tendsto v atTop (𝓝 w)) :
    ∃ u : ℕ → E, Tendsto u atTop (𝓝 w) ∧ ∀ n, u (φ n) = v n := by
  classical
  let u : ℕ → E := fun m => if m ∈ range φ then v (Function.invFun φ m) else w
  refine ⟨u, ?_, ?_⟩
  · apply Metric.tendsto_atTop.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hv ε hε
    refine ⟨φ N, ?_⟩
    intro m hm
    by_cases h : m ∈ range φ
    · obtain ⟨n, rfl⟩ := h
      have hn : N ≤ n := hφ.le_iff_le.mp hm
      change dist (if φ n ∈ range φ then v (Function.invFun φ (φ n)) else w) w < ε
      rw [if_pos (mem_range_self n), Function.leftInverse_invFun hφ.injective n]
      exact hN n hn
    · change dist (if m ∈ range φ then v (Function.invFun φ m) else w) w < ε
      rw [if_neg h, dist_self]
      exact hε
  · intro n
    simp only [u, mem_range_self, ↓reduceIte]
    rw [Function.leftInverse_invFun hφ.injective n]

set_option maxHeartbeats 2000000 in
theorem verifiedM508 : M508 := by
  intro d k A J a j b hb hconv hpos
  classical
  by_contra h
  have hf : ∃ᶠ m in atTop, ∃ w, ‖w‖ = 1 ∧ A m w + b m * ‖J m w‖^2 ≤ 0 := by
    simpa only [Filter.not_eventually, not_forall, not_lt, exists_prop] using h
  obtain ⟨φ, hφ, hbad⟩ := extraction_of_frequently_atTop hf
  choose v hvnorm hvbad using hbad
  obtain ⟨w, hw, ψ, hψ, hvlim⟩ :=
    (isCompact_sphere (0 : Vec d) 1).tendsto_subseq (fun n => by simpa [Metric.mem_sphere, dist_zero_right] using hvnorm n)
  have hwnorm : ‖w‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hw
  let σ := φ ∘ ψ
  have hσ : StrictMono σ := hφ.comp hψ
  obtain ⟨u, hulim, hu⟩ := extend_subseq (v ∘ ψ) w σ hσ hvlim
  have hA := (hconv u w hulim).1.comp hσ.tendsto_atTop
  have hJ := (hconv u w hulim).2.comp hσ.tendsto_atTop
  have hbσ := hb.comp hσ.tendsto_atTop
  have hbadσ : ∀ n, A (σ n) (u (σ n)) + b (σ n) * ‖J (σ n) (u (σ n))‖^2 ≤ 0 := by
    intro n
    rw [hu]
    exact hvbad (ψ n)
  have hj : j w = 0 := by
    by_contra hjne
    have hc : 0 < ‖j w‖^2 / 2 := by
      have : 0 < ‖j w‖ := norm_pos_iff.mpr hjne
      positivity
    have hlim := hJ.norm.pow 2
    have heJ : ∀ᶠ n in atTop, ‖j w‖^2 / 2 < ‖J (σ n) (u (σ n))‖^2 :=
      (tendsto_order.mp hlim).1 _ (by nlinarith [hc])
    have heA : ∀ᶠ n in atTop, a w - 1 < A (σ n) (u (σ n)) :=
      (tendsto_order.mp hA).1 _ (by linarith)
    have heB : ∀ᶠ n in atTop, (|a w| + 2) / (‖j w‖^2 / 2) ≤ b (σ n) :=
      (tendsto_atTop.mp hbσ) _
    obtain ⟨n, hnJ, hnA, hnB⟩ := (heJ.and (heA.and heB)).exists
    have hprod : |a w| + 2 ≤ b (σ n) * (‖j w‖^2 / 2) := by
      have := mul_le_mul_of_nonneg_right hnB hc.le
      have heq : (|a w| + 2) / (‖j w‖^2 / 2) * (‖j w‖^2 / 2) = |a w| + 2 := by
        field_simp
      linarith
    have hbnonneg : 0 ≤ b (σ n) := le_trans (div_nonneg (by positivity) hc.le) hnB
    have hmul := mul_le_mul_of_nonneg_left hnJ.le hbnonneg
    have habs := neg_abs_le (a w)
    have := hbadσ n
    nlinarith
  have ha_nonpos : a w ≤ 0 := by
    apply le_of_tendsto hA
    filter_upwards [(tendsto_atTop.mp hbσ) (0:ℝ)] with n hn
    change 0 ≤ b (σ n) at hn
    change A (σ n) (u (σ n)) ≤ 0
    have hpen : 0 ≤ b (σ n) * ‖J (σ n) (u (σ n))‖^2 := mul_nonneg hn (sq_nonneg _)
    linarith [hbadσ n]
  exact (not_lt_of_ge ha_nonpos) (hpos w hwnorm hj)
end Sphere.Proofs
