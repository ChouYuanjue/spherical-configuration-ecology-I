import SphereWork.M539.Part1

/-!
# M539：受限最低者的存在与沿直线的严格单调

单位点组且最大内积不超过 `M < 1` 的集合是紧集，连续势的能量在其上取到最小值，
最小点即受限最低者。沿直线若一阶导数在起点为零、二阶导数在一段上保持符号，
则函数在该段上严格单调。
-/

noncomputable section
open Filter Topology
open scoped RealInnerProductSpace

namespace Sphere.Work.M539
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

/-! ## 沿直线的严格单调 -/

section mono
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {G : V → ℝ} {U : Set V}

theorem strictMono_of_D2 (hG : ContDiffOn ℝ 2 G U) (hU : IsOpen U) {p w : V} {r : ℝ}
    (hr : 0 < r) (hseg : ∀ t ∈ Set.Icc 0 r, p + t • w ∈ U) (h0 : fderiv ℝ G p w = 0)
    (hpos : ∀ t ∈ Set.Icc 0 r, 0 < fderiv ℝ (fderiv ℝ G) (p + t • w) w w) :
    StrictMonoOn (fun t : ℝ => G (p + t • w)) (Set.Icc 0 r) := by
  have hD1 : StrictMonoOn (fun t : ℝ => fderiv ℝ G (p + t • w) w) (Set.Icc 0 r) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 r)
    · intro t ht
      exact (line_hasDerivAt2 hG hU (hseg t ht)).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(line_hasDerivAt2 hG hU (hseg t (Set.Ioo_subset_Icc_self ht))).deriv]
      exact hpos t (Set.Ioo_subset_Icc_self ht)
  apply strictMonoOn_of_deriv_pos (convex_Icc 0 r)
  · intro t ht
    exact (line_hasDerivAt hG hU (hseg t ht)).continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    rw [(line_hasDerivAt hG hU (hseg t (Set.Ioo_subset_Icc_self ht))).deriv]
    have := hD1 ⟨le_rfl, hr.le⟩ (Set.Ioo_subset_Icc_self ht) ht.1
    simp only [zero_smul, add_zero] at this
    linarith

theorem strictAnti_of_D2neg (hG : ContDiffOn ℝ 2 G U) (hU : IsOpen U) {p w : V} {r : ℝ}
    (hr : 0 < r) (hseg : ∀ t ∈ Set.Icc 0 r, p + t • w ∈ U) (h0 : fderiv ℝ G p w = 0)
    (hneg : ∀ t ∈ Set.Icc 0 r, fderiv ℝ (fderiv ℝ G) (p + t • w) w w < 0) :
    StrictAntiOn (fun t : ℝ => G (p + t • w)) (Set.Icc 0 r) := by
  have hD1 : StrictAntiOn (fun t : ℝ => fderiv ℝ G (p + t • w) w) (Set.Icc 0 r) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc 0 r)
    · intro t ht
      exact (line_hasDerivAt2 hG hU (hseg t ht)).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(line_hasDerivAt2 hG hU (hseg t (Set.Ioo_subset_Icc_self ht))).deriv]
      exact hneg t (Set.Ioo_subset_Icc_self ht)
  apply strictAntiOn_of_deriv_neg (convex_Icc 0 r)
  · intro t ht
    exact (line_hasDerivAt hG hU (hseg t ht)).continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    rw [(line_hasDerivAt hG hU (hseg t (Set.Ioo_subset_Icc_self ht))).deriv]
    have := hD1 ⟨le_rfl, hr.le⟩ (Set.Ioo_subset_Icc_self ht) ht.1
    simp only [zero_smul, add_zero] at this
    linarith

end mono

end Sphere.Work.M539
