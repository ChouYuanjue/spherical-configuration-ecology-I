import SphereWork.M539.Ends

/-!
# M539：高度系数为负时的两个端点

由 M538，受限最低者是曲线段 `[0, curveV M]` 上的点。曲线能量在 `v = 0` 的一阶导数为零，
二阶导数保持 `curveCoef 2 s` 的符号：系数为正时能量在曲线段上严格递增，最低者在左端；
为负时严格递减，最低者在右端。反向由紧性存在最低者。
-/

noncomputable section
open Filter Topology

namespace Sphere.Work.M539
open Sphere Sphere.Tasks

theorem curveV_to_zero (hT : Tendsto (fun δ => curveV (codeQ + δ) / δ) (𝓝[>] (0 : ℝ)) (𝓝 eightL)) :
    Tendsto (fun δ => curveV (codeQ + δ)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have h2 : Tendsto (fun δ : ℝ => δ) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have h := hT.mul h2
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
  field_simp

theorem energy_along (f : ℝ → ℝ) (M t : ℝ) :
    Energy (dot f) (alongCurve M t) = EE f ((M, 0) + t • e2) := by
  rw [EE_line]; simp only [F, cpt, alongCurve]

/-- 曲线段上的严格单调（按 `curveCoef 2 s` 的符号）。 -/
theorem curve_mono {s : ℝ} :
    ∃ r > 0, (0 < curveCoef 2 s → ∀ M V, |M - codeQ| < r → 0 < V → V < r →
        StrictMonoOn (fun t => Energy (dot (softExp s)) (alongCurve M t)) (Set.Icc 0 V)) ∧
      (curveCoef 2 s < 0 → ∀ M V, |M - codeQ| < r → 0 < V → V < r →
        StrictAntiOn (fun t => Energy (dot (softExp s)) (alongCurve M t)) (Set.Icc 0 V)) := by
  obtain ⟨r0, hr0, hsm, hpt⟩ := EE_ball (smooth_softExp s)
  have hU := (Metric.isOpen_ball : IsOpen (Metric.ball ((codeQ, 0) : ℝ × ℝ) r0))
  have hb : ((codeQ, 0) : ℝ × ℝ) ∈ Metric.ball (codeQ, 0) r0 := Metric.mem_ball_self hr0
  have hval : fderiv ℝ (fderiv ℝ (EE (softExp s))) (codeQ, 0) e2 e2 = 2 * curveCoef 2 s := by
    rw [EE_D2_base hr0 hsm, curveCoef]; simp only [Nat.factorial]; ring
  have hc := (cont_D2 hsm hU e2).continuousAt (hU.mem_nhds hb)
  -- 两种符号的邻域
  by_cases hpos : 0 < curveCoef 2 s
  · have hev := continuousAt_const.eventually_lt hc
      (show (0 : ℝ) < fderiv ℝ (fderiv ℝ (EE (softExp s))) (codeQ, 0) e2 e2 by rw [hval]; linarith)
    obtain ⟨r1, hr1, hball⟩ := Metric.eventually_nhds_iff.mp hev
    refine ⟨min r0 r1, lt_min hr0 hr1, fun _ M V hM hV0 hVr => ?_, fun h => absurd h (by linarith)⟩
    have hseg : ∀ t ∈ Set.Icc (0 : ℝ) V,
        ((M, 0) : ℝ × ℝ) + t • e2 ∈ Metric.ball ((codeQ, 0) : ℝ × ℝ) (min r0 r1) := by
      intro t ht
      rw [Metric.mem_ball]
      simp only [e2, Prod.smul_mk, smul_eq_mul, mul_zero, mul_one, Prod.mk_add_mk, add_zero,
        zero_add, Prod.dist_eq, Real.dist_eq, sub_zero]
      exact max_lt hM (by rw [abs_of_nonneg ht.1]; linarith [ht.2])
    have hsm' := hsm.mono (Metric.ball_subset_ball (min_le_left r0 r1))
    have hM0 : ((M, 0) : ℝ × ℝ) ∈ Metric.ball (codeQ, 0) r0 := by
      have := hseg 0 ⟨le_rfl, hV0.le⟩
      simp only [zero_smul, add_zero] at this
      exact Metric.ball_subset_ball (min_le_left r0 r1) this
    have h0 := EE_D1_zero hsm hpt hM0
    have hmono := strictMono_of_D2 hsm' Metric.isOpen_ball hV0 hseg h0
      (fun t ht => hball (lt_of_lt_of_le (hseg t ht) (min_le_right _ _)))
    intro x hx y hy hxy
    dsimp only
    rw [energy_along, energy_along]
    exact hmono hx hy hxy
  · by_cases hneg : curveCoef 2 s < 0
    · have hev := hc.eventually_lt continuousAt_const
        (show fderiv ℝ (fderiv ℝ (EE (softExp s))) (codeQ, 0) e2 e2 < 0 by rw [hval]; linarith)
      obtain ⟨r1, hr1, hball⟩ := Metric.eventually_nhds_iff.mp hev
      refine ⟨min r0 r1, lt_min hr0 hr1, fun h => absurd h hpos, fun _ M V hM hV0 hVr => ?_⟩
      have hseg : ∀ t ∈ Set.Icc (0 : ℝ) V,
          ((M, 0) : ℝ × ℝ) + t • e2 ∈ Metric.ball ((codeQ, 0) : ℝ × ℝ) (min r0 r1) := by
        intro t ht
        rw [Metric.mem_ball]
        simp only [e2, Prod.smul_mk, smul_eq_mul, mul_zero, mul_one, Prod.mk_add_mk, add_zero,
          zero_add, Prod.dist_eq, Real.dist_eq, sub_zero]
        exact max_lt hM (by rw [abs_of_nonneg ht.1]; linarith [ht.2])
      have hsm' := hsm.mono (Metric.ball_subset_ball (min_le_left r0 r1))
      have hM0 : ((M, 0) : ℝ × ℝ) ∈ Metric.ball (codeQ, 0) r0 := by
        have := hseg 0 ⟨le_rfl, hV0.le⟩
        simp only [zero_smul, add_zero] at this
        exact Metric.ball_subset_ball (min_le_left r0 r1) this
      have h0 := EE_D1_zero hsm hpt hM0
      have hanti := strictAnti_of_D2neg hsm' Metric.isOpen_ball hV0 hseg h0
        (fun t ht => hball (lt_of_lt_of_le (hseg t ht) (min_le_right _ _)))
      intro x hx y hy hxy
      dsimp only
      rw [energy_along, energy_along]
      exact hanti hx hy hxy
    · exact ⟨r0, hr0, fun h => absurd h hpos, fun h => absurd h hneg⟩

end Sphere.Work.M539
