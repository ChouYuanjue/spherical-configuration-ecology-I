/- Adapted from SphereWork/M539/Exist.lean by @Fenyutanchan,
   Phat-137/spherical-configuration-ecology-I #821, CC BY-NC 4.0.
   Source tree 49a0b18657115d659975d253bac5a0cf8c05683c.
   M549 uses local names and imports. Retained compact existence only. -/
import SphereWork.M549.Basic

/-!
# M539：受限最低者的存在与沿直线的严格单调

单位点组且最大内积不超过 `M < 1` 的集合是紧集，连续势的能量在其上取到最小值，
最小点即受限最低者。沿直线若一阶导数在起点为零、二阶导数在一段上保持符号，
则函数在该段上严格单调。
-/

noncomputable section
open Filter Topology
open scoped RealInnerProductSpace

namespace Sphere.Proofs.M549Work
open Sphere Sphere.Tasks

/-! ## 存在 -/

theorem energy_continuous {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous (fun Z : Points 8 => Energy (dot f) Z) := by
  unfold Energy dot
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
  exact hf.comp ((continuous_apply i).inner (continuous_apply j))

theorem capMin_exists {f : ℝ → ℝ} (hf : Continuous f) {M : ℝ} (hM : M < 1) {Y : Points 8}
    (hY : Configuration Y) (hYM : MaxLe Y M) : ∃ Z : Points 8, capMin f M Z := by
  set K : Set (Points 8) := {Z | (∀ i, ‖Z i‖ = 1) ∧ MaxLe Z M} with hK
  have hclosed : IsClosed K := by
    have h1 : IsClosed {Z : Points 8 | ∀ i, ‖Z i‖ = 1} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun i =>
        isClosed_eq ((continuous_apply i).norm) continuous_const
    have h2 : IsClosed {Z : Points 8 | MaxLe Z M} := by
      simp only [MaxLe, Set.ofPred_forall]
      refine isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ => ?_
      exact isClosed_le ((continuous_apply i).inner (continuous_apply j)) continuous_const
    exact h1.inter h2
  have hsub : K ⊆ Metric.closedBall 0 1 := by
    intro Z hZ
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
    rw [hZ.1 i]
  have hcpt : IsCompact K := (isCompact_closedBall 0 1).of_isClosed_subset hclosed hsub
  have hne : K.Nonempty := ⟨Y, hY.2, hYM⟩
  obtain ⟨Z, hZK, hZmin⟩ := hcpt.exists_isMinOn hne (energy_continuous hf).continuousOn
  refine ⟨Z, ⟨fun i j hij => ?_, hZK.1⟩, hZK.2, fun W hW hWM => hZmin ⟨hW.2, hWM⟩⟩
  by_contra hne'
  rcases lt_or_gt_of_ne hne' with h | h
  · have := hZK.2 i j h
    rw [hij, real_inner_self_eq_norm_sq, hZK.1 j] at this
    linarith
  · have := hZK.2 j i h
    rw [← hij, real_inner_self_eq_norm_sq, hZK.1 i] at this
    linarith

end Sphere.Proofs.M549Work
