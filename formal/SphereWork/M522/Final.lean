import SphereWork.M522.Coords
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# M522：组合与间隙的界

间隙角 `arccos((t - M²)/(1 - M²))` 在编码值 `(codeM, (3m²-1)/2)` 处光滑、取 `2π/3`，
因而局部 Lipschitz。约束极小者经 M518、M520 定位到离编码 `Cδ` 以内后，九条接触边取等，
两个定向条件由连续性成立，点组全等于 `gapPoints (codeM+δ) z`，且
`|z₀|, |z₁| ≤ K(1+2C)δ`、`z₂ = -(z₀+z₁)`。
-/

noncomputable section
open scoped RealInnerProductSpace
open Filter Topology

namespace Sphere.Work.M522
open Sphere Sphere.Tasks

/-! ## 间隙角的 Lipschitz 估计 -/

theorem cosU_base : cosU codeM uq = -(1 / 2) := by
  obtain ⟨m1, m2, -⟩ := num_facts
  unfold cosU uq
  have h : (1 - codeM ^ 2) ≠ 0 := by nlinarith
  field_simp
  ring

theorem arccos_neg_half : Real.arccos (-(1 / 2)) = 2 * Real.pi / 3 := by
  rw [← cos_two_pi_div_three, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]

theorem cd_angF : ContDiffAt ℝ 1 (fun p : ℝ × ℝ => Real.arccos (cosU p.1 p.2)) (codeM, uq) := by
  obtain ⟨m1, m2, -⟩ := num_facts
  have hd : (1 - codeM ^ 2) ≠ 0 := by nlinarith
  have hc : ContDiffAt ℝ 1 (fun p : ℝ × ℝ => cosU p.1 p.2) (codeM, uq) := by
    unfold cosU
    exact (contDiffAt_snd.sub (contDiffAt_fst.pow 2)).div
      (contDiffAt_const.sub (contDiffAt_fst.pow 2)) hd
  have ha : ContDiffAt ℝ 1 Real.arccos (cosU codeM uq) := by
    rw [cosU_base]
    exact Real.contDiffAt_arccos (by norm_num) (by norm_num)
  exact ContDiffAt.comp (g := Real.arccos) (f := fun p : ℝ × ℝ => cosU p.1 p.2) (codeM, uq) ha hc

theorem lip_ang : ∃ K : ℝ, 0 ≤ K ∧ ∃ ρ > 0, ∀ M t : ℝ, |M - codeM| < ρ → |t - uq| < ρ →
    |Real.arccos (cosU M t) - 2 * Real.pi / 3| ≤ K * max |M - codeM| |t - uq| ∧
      |cosU M t| < 1 := by
  obtain ⟨K, s1, hs1, hL⟩ := cd_angF.exists_lipschitzOnWith
  have hcont : ContinuousAt (fun p : ℝ × ℝ => cosU p.1 p.2) (codeM, uq) := by
    obtain ⟨m1, m2, -⟩ := num_facts
    have hd : (1 - codeM ^ 2) ≠ 0 := by nlinarith
    unfold cosU
    exact ((continuous_snd.sub (continuous_fst.pow 2)).continuousAt).div
      (continuous_const.sub (continuous_fst.pow 2)).continuousAt hd
  have hs2 : ∀ᶠ p : ℝ × ℝ in 𝓝 (codeM, uq), |cosU p.1 p.2| < 1 := by
    have : |cosU codeM uq| < 1 := by rw [cosU_base]; norm_num
    exact hcont.abs.eventually_lt continuousAt_const this
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hs1 hs2)
  refine ⟨K, K.2, ρ, hρ, fun M t hM ht => ?_⟩
  have hmem : (M, t) ∈ Metric.ball (codeM, uq) ρ := by
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    exact max_lt hM ht
  have hmem0 : (codeM, uq) ∈ s1 := (hball (Metric.mem_ball_self hρ)).1
  refine ⟨?_, (hball hmem).2⟩
  have := hL.dist_le_mul _ (hball hmem).1 _ hmem0
  simp only [Real.dist_eq, Prod.dist_eq] at this
  rw [cosU_base, arccos_neg_half] at this
  exact this

/-! ## 编码处的定向 -/

theorem xyz_sub (a b c d e f : ℝ) : xyz a b c - xyz d e f = xyz (a - d) (b - e) (c - f) := by
  ext k; fin_cases k <;> simp [xyz]

theorem xyz_smul (r a b c : ℝ) : r • xyz a b c = xyz (r * a) (r * b) (r * c) := by
  ext k; fin_cases k <;> simp [xyz]

theorem E1_O : E1 optSeven = xyz 1 0 0 := by
  obtain ⟨m1, m2, -⟩ := num_facts
  have hr : 0 < Real.sqrt (1 - codeM ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
  have e01 : ⟪optSeven 0, optSeven 1⟫ = codeM := by rw [gram_O]; rfl
  rw [E1_eq optSeven_norm e01, optSeven_0, optSeven_1, polar_eq, Real.cos_zero,
    Real.sin_zero, xyz_smul, xyz_sub, xyz_smul]
  exact xyz_ext (by simp [hr.ne']) (by simp) (by simp)

theorem E2_O : E2 optSeven = xyz 0 1 0 := by
  unfold E2
  rw [E1_O, optSeven_0]
  unfold cross
  simp only [xyz_apply0, xyz_apply1, xyz_apply2]
  exact xyz_ext (by ring) (by ring) (by ring)

theorem orient_O : 0 < ⟪optSeven 3, E2 optSeven⟫ ∧
    0 < ⟪optSeven 3, E1 optSeven⟫ * ⟪optSeven 5, E2 optSeven⟫ -
      ⟪optSeven 3, E2 optSeven⟫ * ⟪optSeven 5, E1 optSeven⟫ := by
  obtain ⟨m1, m2, -⟩ := num_facts
  have hr : 0 < Real.sqrt (1 - codeM ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
  have hs : 0 < Real.sin (Real.pi / 3) := Real.sin_pos_of_pos_of_lt_pi (by positivity)
    (by linarith [Real.pi_pos])
  have s2 : Real.sin (2 * Real.pi / 3) = Real.sin (Real.pi / 3) := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub]
  have s4 : Real.sin (4 * Real.pi / 3) = -Real.sin (Real.pi / 3) := by
    rw [show 4 * Real.pi / 3 = Real.pi / 3 + Real.pi by ring, Real.sin_add_pi]
  rw [E1_O, E2_O, optSeven_3, optSeven_5, polar_eq, polar_eq, inner_xyz, inner_xyz, inner_xyz,
    inner_xyz, cos_two_pi_div_three, cos_four_pi_div_three, s2, s4]
  constructor
  · nlinarith [mul_pos hr hs]
  · nlinarith [mul_pos (mul_pos hr hr) hs]

theorem contAt_E1 : ContinuousAt E1 optSeven := by
  have hg : Continuous (fun X : Points 7 => X 1 - ⟪X 0, X 1⟫ • X 0) := by fun_prop
  have h0 : optSeven 1 - ⟪optSeven 0, optSeven 1⟫ • optSeven 0 ≠ 0 := by
    intro h
    have := congrArg norm h
    rw [norm_zero] at this
    have he := congrArg (fun v => ‖v‖⁻¹ • v) h
    have h1 : E1 optSeven = 0 := by unfold E1; rw [h]; simp
    rw [E1_O] at h1
    have := congrArg (fun v : E => v 0) h1
    simp [xyz] at this
  have hn : ContinuousAt (fun X : Points 7 => ‖X 1 - ⟪X 0, X 1⟫ • X 0‖⁻¹) optSeven :=
    (hg.norm.continuousAt).inv₀ (norm_ne_zero_iff.mpr h0)
  exact hn.smul hg.continuousAt

theorem near_orient : ∀ᶠ X in 𝓝 optSeven, 0 < ⟪X 3, E2 X⟫ ∧
    0 < ⟪X 3, E1 X⟫ * ⟪X 5, E2 X⟫ - ⟪X 3, E2 X⟫ * ⟪X 5, E1 X⟫ := by
  obtain ⟨o3, o5⟩ := orient_O
  have hE1 := contAt_E1
  have hcr : Continuous (fun p : E × E => cross p.1 p.2) := by
    unfold cross xyz; fun_prop
  have hE2 : ContinuousAt E2 optSeven := by
    unfold E2
    exact hcr.continuousAt.comp (f := fun X : Points 7 => (X 0, E1 X))
      ((continuous_apply 0).continuousAt.prodMk hE1)
  have c3 : ContinuousAt (fun X : Points 7 => ⟪X 3, E2 X⟫) optSeven :=
    (continuous_apply 3).continuousAt.inner hE2
  have c5 : ContinuousAt (fun X : Points 7 => ⟪X 3, E1 X⟫ * ⟪X 5, E2 X⟫ -
      ⟪X 3, E2 X⟫ * ⟪X 5, E1 X⟫) optSeven :=
    (((continuous_apply 3).continuousAt.inner hE1).mul
      ((continuous_apply 5).continuousAt.inner hE2)).sub
      (c3.mul ((continuous_apply 5).continuousAt.inner hE1))
  filter_upwards [continuousAt_const.eventually_lt c3 o3,
    continuousAt_const.eventually_lt c5 o5] with X h1 h2
  exact ⟨h1, h2⟩

/-! ## 内积的扰动 -/

theorem inner_close {X : Points 7} {r : ℝ} (hX : ∀ j, ‖X j‖ = 1)
    (hXO : ∀ i, ‖optSeven i - X i‖ ≤ r) (i j : Fin 7) :
    |⟪X i, X j⟫ - ⟪optSeven i, optSeven j⟫| ≤ 2 * r := by
  have e : ⟪X i, X j⟫ - ⟪optSeven i, optSeven j⟫ =
      ⟪X i - optSeven i, X j⟫ + ⟪optSeven i, X j - optSeven j⟫ := by
    rw [inner_sub_left, inner_sub_right]; ring
  rw [e]
  have a1 := abs_real_inner_le_norm (X i - optSeven i) (X j)
  have a2 := abs_real_inner_le_norm (optSeven i) (X j - optSeven j)
  rw [hX j, mul_one, norm_sub_rev] at a1
  rw [optSeven_norm i, one_mul, norm_sub_rev] at a2
  calc |⟪X i - optSeven i, X j⟫ + ⟪optSeven i, X j - optSeven j⟫|
      ≤ |⟪X i - optSeven i, X j⟫| + |⟪optSeven i, X j - optSeven j⟫| := abs_add_le _ _
    _ ≤ r + r := add_le_add (a1.trans (hXO i)) (a2.trans (hXO j))
    _ = 2 * r := by ring

theorem ev_mul_lt (K : ℝ) {r : ℝ} (hr : 0 < r) : ∀ᶠ δ in 𝓝[>] (0 : ℝ), K * δ < r := by
  have ht : Tendsto (fun δ : ℝ => K * δ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have : Tendsto (fun δ : ℝ => K * δ) (𝓝 (0 : ℝ)) (𝓝 (K * 0)) :=
      (continuous_const.mul continuous_id).tendsto 0
    rw [mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  exact ht.eventually (eventually_lt_nhds hr)

theorem dist_le_of_pts {W V : Points 7} {r : ℝ} (hr : 0 ≤ r) (h : ∀ j, ‖W j - V j‖ ≤ r) :
    dist W V ≤ r :=
  (dist_pi_le_iff hr).mpr (fun j => by rw [dist_eq_norm]; exact h j)

/-! ## 组合 -/

/-- 固定 `δ` 的主步骤。 -/
theorem step522 {s C K ρ r1 r2 δ : ℝ} {X : Points 7}
    (heq : ∀ X : Points 7, dist X optSeven < r1 → ∀ M : ℝ, codeM ≤ M → M < 1 →
      capMin (softExp s) M X →
        ⟪X 0, X 1⟫ = M ∧ ⟪X 0, X 3⟫ = M ∧ ⟪X 0, X 5⟫ = M ∧
        ⟪X 1, X 2⟫ = M ∧ ⟪X 2, X 3⟫ = M ∧ ⟪X 3, X 4⟫ = M ∧
        ⟪X 4, X 5⟫ = M ∧ ⟪X 5, X 6⟫ = M ∧ ⟪X 1, X 6⟫ = M)
    (hlip : ∀ M t : ℝ, |M - codeM| < ρ → |t - uq| < ρ →
      |Real.arccos (cosU M t) - 2 * Real.pi / 3| ≤ K * max |M - codeM| |t - uq| ∧
        |cosU M t| < 1)
    (hor : ∀ ⦃X : Points 7⦄, dist X optSeven < r2 → 0 < ⟪X 3, E2 X⟫ ∧
      0 < ⟪X 3, E1 X⟫ * ⟪X 5, E2 X⟫ - ⟪X 3, E2 X⟫ * ⟪X 5, E1 X⟫)
    (hK0 : 0 ≤ K) (hC : 0 < C) (hδ0 : 0 < δ) (d1 : C * δ < r1) (d2 : C * δ < r2)
    (d3 : 1 * δ < ρ) (d4 : 2 * C * δ < ρ) (d5 : 1 * δ < 1 / 2)
    (d6 : K * (1 + 2 * C) * δ < Real.pi / 12)
    (hcap : capMin (softExp s) (codeM + δ) X) (hXO : ∀ i, ‖optSeven i - X i‖ ≤ C * δ) :
    ∃ z : Vec 3, (∑ i, z i) = 0 ∧ ‖z‖ ≤ (2 * (K * (1 + 2 * C)) + 1) * δ ∧
      shape X = shape (gapPoints (codeM + δ) z) := by
  have hpi := Real.pi_pos
  have hXn : ∀ i, ‖X i‖ = 1 := hcap.1.2
  obtain ⟨m1, m2, -⟩ := num_facts
  have hM0 : 0 < codeM + δ := by linarith
  have hM1 : codeM + δ < 1 := by linarith
  have hCδ : 0 ≤ C * δ := by positivity
  have hdist : dist X optSeven ≤ C * δ :=
    dist_le_of_pts hCδ fun j => by rw [norm_sub_rev]; exact hXO j
  obtain ⟨e01, e03, e05, e12, e23, e34, e45, e56, e16⟩ :=
    heq X (by linarith) (codeM + δ) (by linarith) hM1 hcap
  obtain ⟨ho3, ho5⟩ := hor (by linarith : dist X optSeven < r2)
  have i13 := inner_close hXn hXO 1 3
  have i35 := inner_close hXn hXO 3 5
  rw [gram_O, show gtab 1 3 = uq from rfl] at i13
  rw [gram_O, show gtab 3 5 = uq from rfl] at i35
  have hMq : |codeM + δ - codeM| = δ := by rw [add_sub_cancel_left, abs_of_pos hδ0]
  have e1 : (1 + 2 * C) * δ = δ + 2 * (C * δ) := by ring
  have hmax : ∀ t : ℝ, |t - uq| ≤ 2 * (C * δ) →
      max |codeM + δ - codeM| |t - uq| ≤ (1 + 2 * C) * δ := by
    intro t ht
    rw [hMq, e1]
    exact max_le (by linarith) (by linarith)
  obtain ⟨l13, c13⟩ := hlip (codeM + δ) ⟪X 1, X 3⟫ (by rw [hMq]; linarith) (by linarith)
  obtain ⟨l35, c35⟩ := hlip (codeM + δ) ⟪X 3, X 5⟫ (by rw [hMq]; linarith) (by linarith)
  have e2 : K * (1 + 2 * C) * δ = K * ((1 + 2 * C) * δ) := by ring
  have b13 : |Real.arccos (cosU (codeM + δ) ⟪X 1, X 3⟫) - 2 * Real.pi / 3| ≤
      K * (1 + 2 * C) * δ :=
    l13.trans (by rw [e2]; exact mul_le_mul_of_nonneg_left (hmax _ i13) hK0)
  have b35 : |Real.arccos (cosU (codeM + δ) ⟪X 3, X 5⟫) - 2 * Real.pi / 3| ≤
      K * (1 + 2 * C) * δ :=
    l35.trans (by rw [e2]; exact mul_le_mul_of_nonneg_left (hmax _ i35) hK0)
  have hω : Real.pi < Real.arccos (cosU (codeM + δ) ⟪X 1, X 3⟫) +
      Real.arccos (cosU (codeM + δ) ⟪X 3, X 5⟫) := by
    have := (abs_le.mp b13).1
    have := (abs_le.mp b35).1
    linarith
  have hrep := gap_rep hXn hcap.1.1 hM0 hM1 e01 e03 e05 e12 e23 e34 e45 e56 e16 ho3 ho5
    c13 c35 hω
  refine ⟨gapZ (codeM + δ) X, gapZ_sum _ X, ?_, hrep⟩
  have hB0 : 0 ≤ K * (1 + 2 * C) * δ := by positivity
  have e3 : (2 * (K * (1 + 2 * C)) + 1) * δ = 2 * (K * (1 + 2 * C) * δ) + δ := by ring
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
  rw [Real.norm_eq_abs, e3]
  have hz2 : gapZ (codeM + δ) X 2 =
      -((Real.arccos (cosU (codeM + δ) ⟪X 1, X 3⟫) - 2 * Real.pi / 3) +
        (Real.arccos (cosU (codeM + δ) ⟪X 3, X 5⟫) - 2 * Real.pi / 3)) := by
    show 2 * Real.pi - _ - _ - 2 * Real.pi / 3 = _; ring
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by fin_cases i <;> simp) with rfl | rfl | rfl
  · show |Real.arccos (cosU (codeM + δ) ⟪X 1, X 3⟫) - 2 * Real.pi / 3| ≤ _
    linarith
  · show |Real.arccos (cosU (codeM + δ) ⟪X 3, X 5⟫) - 2 * Real.pi / 3| ≤ _
    linarith
  · rw [hz2, abs_neg]
    exact (abs_add_le _ _).trans (by linarith)

/-- M522。 -/
theorem m522 (hM518 : M518) (hM520 : M520) (hM521 : M521) : M522 := by
  intro s hs
  obtain ⟨a, b, ha, hb, hforce⟩ := hM521 s hs
  obtain ⟨C, hC, hloc⟩ := localize hM518 hM520
  obtain ⟨r1, hr1, heq⟩ := all_eq hs ha hb hforce
  obtain ⟨K, hK0, ρ, hρ, hlip⟩ := lip_ang
  obtain ⟨r2, hr2, hor⟩ := Metric.eventually_nhds_iff.mp near_orient
  refine ⟨2 * (K * (1 + 2 * C)) + 1, by positivity, ?_⟩
  filter_upwards [hloc, self_mem_nhdsWithin, ev_mul_lt C hr1, ev_mul_lt C hr2,
    ev_mul_lt 1 hρ, ev_mul_lt (2 * C) hρ, ev_mul_lt 1 (by norm_num : (0 : ℝ) < 1 / 2),
    ev_mul_lt (K * (1 + 2 * C)) (by positivity : 0 < Real.pi / 12)]
    with δ hl hδ d1 d2 d3 d4 d5 d6
  intro X hcap
  obtain ⟨Q, σ, hQ⟩ := hl X hcap.1 hcap.2.1
  have hsh : shape (fun i => Q (X (σ i))) = shape X := shape_of_pts Q σ fun i => rfl
  have hcapY : capMin (softExp s) (codeM + δ) (fun i => Q (X (σ i))) :=
    capMin_shape hcap hsh.symm
  obtain ⟨z, hz, hzn, hzs⟩ := step522 heq hlip hor hK0 hC hδ d1 d2 d3 d4 d5 d6 hcapY hQ
  exact ⟨z, hz, hzn, hsh.symm.trans hzs⟩

end Sphere.Work.M522
