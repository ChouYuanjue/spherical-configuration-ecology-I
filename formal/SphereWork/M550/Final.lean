import SphereWork.M550.Mat
import SphereWork.M550.Root

/-!
# M550：三处曲线点附近的分组秩

取 `M = q + δ`、`V = curveV M`。由 M538，`V > 0`、`curveU M V = V` 且 `V/δ → eightL`，
故三处曲线点的参数都趋于编码点：点组趋于 `X0`，数值界 `Good` 与两个因子的正性成立。
`curveU M v - v` 在 `[0, η)` 上严格递减且在 `V` 处为零，故左端 `u > 0`、中点 `u > V/2`，
右端 `u = v = V`；由此得到高度次序与各探针边集的饱和。饱和在曲线点附近保持，
行列式在 `X0` 附近非零，取两者半径的最小值；再经商距离选统一标号与正交坐标。
-/

noncomputable section
open scoped RealInnerProductSpace
open Filter Topology

namespace Sphere.Work.M550
open Sphere Sphere.Tasks

/-! ## 参数到点组 -/

/-- 由四个参数得到的点组。 -/
def ringP (p : P4) : Points 8 := ring8 (hA p) (hB p) (hH p) (hE p) (hC p) (hS p)

theorem cont_xyz {f g k : P4 → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hk : Continuous k) : Continuous (fun p => xyz (f p) (g p) (k p)) := by
  unfold xyz; fun_prop

theorem cont_ringP : Continuous ringP := by
  have := cont_R; have := cont_hA; have := cont_hB; have := cont_hH; have := cont_hE
  have := cont_hC; have := cont_hS
  refine continuous_pi fun i => ?_
  fin_cases i <;> apply cont_xyz <;> fun_prop

theorem ringP_tendsto : Tendsto ringP (𝓝 base) (𝓝 X0) := by
  rw [X0_eq]; exact cont_ringP.tendsto base

/-- 本引理取自本人在 PR #821（M539）中的 `CaseCurve.lean`。 -/
theorem curveV_to_zero (hT : Tendsto (fun δ => curveV (codeQ + δ) / δ) (𝓝[>] (0 : ℝ))
    (𝓝 eightL)) : Tendsto (fun δ => curveV (codeQ + δ)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have h2 : Tendsto (fun δ : ℝ => δ) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have h := hT.mul h2
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
  field_simp

theorem pair_tendsto {f : ℝ → ℝ} (hf : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    Tendsto (fun δ : ℝ => ((codeQ + δ, f δ) : ℝ × ℝ)) (𝓝[>] (0 : ℝ)) (𝓝 (codeQ, 0)) := by
  have h1 : Tendsto (fun δ : ℝ => codeQ + δ) (𝓝[>] (0 : ℝ)) (𝓝 codeQ) := by
    have := (tendsto_const_nhds (x := codeQ)).add
      (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0))
    simpa using this
  exact h1.prodMk_nhds hf

theorem sqrt_exp_lt {M x y : ℝ} (hM : 0 < M) (h : x < y) :
    Real.sqrt M * Real.exp x < Real.sqrt M * Real.exp y :=
  mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr h) (Real.sqrt_pos.mpr hM)

/-! ## 一处曲线点 -/

theorem local_rank {r : ℕ} (S : Fin r → Finset (Fin 8 × Fin 8))
    (T : Fin r → Points 8 → Points 8) (hS : ∀ m, ∀ p ∈ S m, p.1 < p.2)
    (hT : ∀ k (Y : Points 8), (∀ i, ‖Y i‖ = 1) → Tangent Y (T k Y)) {ε : ℝ} (hε : 0 < ε)
    (hball : ∀ ⦃Y⦄, dist Y X0 < ε → (probeMat Y S (fun k => T k Y)).det ≠ 0)
    {P : Points 8} (hP : dist P X0 < ε / 2) (hsat : ∀ m, Sat P (S m)) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ X : Points 8, Configuration X → dist (shape X) (shape P) < ρ →
      EdgeRank X r := by
  have hsatev : ∀ᶠ Y in 𝓝 P, ∀ m, Sat Y (S m) :=
    Filter.eventually_all.mpr fun m => sat_eventually (hsat m)
  obtain ⟨ρ, hρ, hρball⟩ := Metric.eventually_nhds_iff.mp hsatev
  refine ⟨min ρ (ε / 2), lt_min hρ (half_pos hε), fun X hX hd => ?_⟩
  refine edgeRank_of_shape (fun Y hY hYP => ?_) hX.2 hd
  have h1 : dist Y P < ρ := lt_of_lt_of_le hYP (min_le_left _ _)
  have h2 : dist Y P < ε / 2 := lt_of_lt_of_le hYP (min_le_right _ _)
  refine edgeRank_of_probe S (fun k => T k Y) (fun k => hT k Y hY) hS (hρball h1) (hball ?_)
  calc dist Y X0 ≤ dist Y P + dist P X0 := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add h2 hP
    _ = ε := by ring

/-- 沿曲线的共同事件。 -/
theorem curve_events (hM538 : M538) {f : ℝ → ℝ} (hf : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      (0 < curveV (codeQ + δ) ∧ curveU (codeQ + δ) (curveV (codeQ + δ)) = curveV (codeQ + δ)) ∧
      Good (hA (cpt (codeQ + δ) (f δ))) (hB (cpt (codeQ + δ) (f δ)))
        (hH (cpt (codeQ + δ) (f δ))) (hE (cpt (codeQ + δ) (f δ)))
        (hC (cpt (codeQ + δ) (f δ))) (hS (cpt (codeQ + δ) (f δ))) ∧
      (0 < codeQ + δ ∧ 0 < cr (codeQ + δ) (f δ) ∧ 0 < cd (codeQ + δ) (f δ)) ∧
      (0 < B4P (cpt (codeQ + δ) (f δ)) ∧ 0 < B5P (cpt (codeQ + δ) (f δ))) ∧
      dist (ringP (cpt (codeQ + δ) (f δ))) X0 < ε / 2 := by
  obtain ⟨-, hcurve, -⟩ := hM538
  have hpar := pair_tendsto hf
  have hcpt := cpt_tendsto.comp hpar
  have hX : ∀ᶠ δ in 𝓝[>] (0 : ℝ), dist (ringP (cpt (codeQ + δ) (f δ))) X0 < ε / 2 :=
    (ringP_tendsto.comp hcpt) (Metric.ball_mem_nhds X0 (half_pos hε))
  filter_upwards [hcurve, hcpt.eventually good_near, hpar.eventually curve_dom,
    hcpt.eventually B_near, hX] with δ hc hG hdom hB hXd
  exact ⟨⟨hc.1, hc.2.1⟩, hG, hdom, hB, hXd⟩

/-- `curveU M v - v` 在 `[0, V)` 上为正。 -/
theorem curve_pos (hM538 : M538) : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ v, 0 ≤ v →
    v < curveV (codeQ + δ) → v < curveU (codeQ + δ) v := by
  obtain ⟨hT, hcurve, -⟩ := hM538
  have hV0 := curveV_to_zero hT
  obtain ⟨η, hη, hb⟩ := box_exists (show (0 : ℝ) < 1 / 2 by norm_num)
  have hVη : ∀ᶠ δ in 𝓝[>] (0 : ℝ), curveV (codeQ + δ) < η := hV0 (Iio_mem_nhds hη)
  have hMη : ∀ᶠ δ in 𝓝[>] (0 : ℝ), |codeQ + δ - codeQ| < η := by
    have : ∀ᶠ δ in 𝓝 (0 : ℝ), |δ| < η := by
      have := (continuous_abs.tendsto (0 : ℝ)) (Iio_mem_nhds (show |(0 : ℝ)| < η by simpa))
      exact this
    filter_upwards [nhdsWithin_le_nhds this] with δ hδ
    rwa [add_sub_cancel_left]
  filter_upwards [hcurve, hVη, hMη] with δ hc hVη hMη v hv0 hvV
  obtain ⟨hVpos, hUV, -⟩ := hc
  have hanti := g_strictAnti (by norm_num) hb hMη
  have h := hanti ⟨hv0, hvV.trans hVη⟩ ⟨hVpos.le, hVη⟩ hvV
  simp only [gfun] at h
  linarith

/-! ## 三处 -/

theorem tan_left : ∀ k (Y : Points 8), (∀ i, ‖Y i‖ = 1) → Tangent Y (leftT k Y) := by
  intro k Y hY; fin_cases k <;> exact tvec_tangent hY _ _
theorem tan_mid : ∀ k (Y : Points 8), (∀ i, ‖Y i‖ = 1) → Tangent Y (midT k Y) := by
  intro k Y hY; fin_cases k <;> exact tvec_tangent hY _ _
theorem tan_right : ∀ k (Y : Points 8), (∀ i, ‖Y i‖ = 1) → Tangent Y (rightT k Y) := by
  intro k Y hY; fin_cases k <;> exact tvec_tangent hY _ _

theorem rel_cpt {M v : ℝ}
    (hG : Good (hA (cpt M v)) (hB (cpt M v)) (hH (cpt M v)) (hE (cpt M v))
      (hC (cpt M v)) (hS (cpt M v)))
    (hdom : 0 < M ∧ 0 < cr M v ∧ 0 < cd M v) :
    Rel (hA (cpt M v)) (hB (cpt M v)) (hH (cpt M v)) (hE (cpt M v))
      (hC (cpt M v)) (hS (cpt M v)) M := by
  obtain ⟨c1, c2⟩ := curve_contacts hG hdom.1 hdom.2.1 hdom.2.2
  exact ⟨hG, hAH (cpt M v) hdom.1.le, hBE (cpt M v) hdom.1.le, c1, c2⟩

theorem left_case (hM538 : M538) : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∃ ρ : ℝ, 0 < ρ ∧
    ∀ X : Points 8, Configuration X →
      dist (shape X) (shape (alongCurve (codeQ + δ) 0)) < ρ → EdgeRank X 4 := by
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp left_near
  filter_upwards [curve_events hM538 (f := fun _ => 0) tendsto_const_nhds hε,
    curve_pos hM538] with δ hev hpos
  obtain ⟨⟨hVpos, -⟩, hG, hdom, -, hXd⟩ := hev
  have hu := hpos 0 le_rfl hVpos
  have hR := rel_cpt hG hdom
  have hM := hdom.1
  have h1 : hB (cpt (codeQ + δ) 0) < hA (cpt (codeQ + δ) 0) := sqrt_exp_lt hM hu
  have h2 : hE (cpt (codeQ + δ) 0) = hB (cpt (codeQ + δ) 0) := by
    simp [hE, hB, cpt]
  have h3 : hH (cpt (codeQ + δ) 0) < hB (cpt (codeQ + δ) 0) := sqrt_exp_lt hM (by
    simp only [cpt]; linarith)
  rw [along_eq]
  exact local_rank leftS leftT leftS_lt tan_left hε hball hXd (left_sat hR h1 h2 h3)

theorem mid_case (hM538 : M538) : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∃ ρ : ℝ, 0 < ρ ∧
    ∀ X : Points 8, Configuration X →
      dist (shape X) (shape (alongCurve (codeQ + δ) (curveV (codeQ + δ) / 2))) < ρ →
        EdgeRank X 7 := by
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp mid_near
  have hf : Tendsto (fun δ => curveV (codeQ + δ) / 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using (curveV_to_zero hM538.1).div_const 2
  filter_upwards [curve_events hM538 hf hε, curve_pos hM538] with δ hev hpos
  obtain ⟨⟨hVpos, -⟩, hG, hdom, hBB, hXd⟩ := hev
  set V := curveV (codeQ + δ) with hVdef
  have hu := hpos (V / 2) (by positivity) (by linarith)
  have hR := rel_cpt hG hdom
  have hM := hdom.1
  have h1 : hB (cpt (codeQ + δ) (V / 2)) < hA (cpt (codeQ + δ) (V / 2)) := sqrt_exp_lt hM hu
  have h2 : hE (cpt (codeQ + δ) (V / 2)) < hB (cpt (codeQ + δ) (V / 2)) :=
    sqrt_exp_lt hM (by simp only [cpt]; linarith)
  have h3 : hH (cpt (codeQ + δ) (V / 2)) < hE (cpt (codeQ + δ) (V / 2)) :=
    sqrt_exp_lt hM (by simp only [cpt]; linarith)
  rw [along_eq]
  exact local_rank midS midT midS_lt tan_mid hε hball hXd (mid_sat hR h1 h2 h3 hBB.1 hBB.2)

theorem right_case (hM538 : M538) : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∃ ρ : ℝ, 0 < ρ ∧
    ∀ X : Points 8, Configuration X →
      dist (shape X) (shape (alongCurve (codeQ + δ) (curveV (codeQ + δ)))) < ρ →
        EdgeRank X 4 := by
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp right_near
  filter_upwards [curve_events hM538 (curveV_to_zero hM538.1) hε] with δ hev
  obtain ⟨⟨hVpos, hUV⟩, hG, hdom, hBB, hXd⟩ := hev
  set V := curveV (codeQ + δ) with hVdef
  have hR := rel_cpt hG hdom
  have hM := hdom.1
  have h1 : hB (cpt (codeQ + δ) V) = hA (cpt (codeQ + δ) V) := by
    simp only [hB, hA, cpt, hUV]
  have h2 : hE (cpt (codeQ + δ) V) < hB (cpt (codeQ + δ) V) :=
    sqrt_exp_lt hM (by simp only [cpt]; linarith)
  have h3 : hH (cpt (codeQ + δ) V) = hE (cpt (codeQ + δ) V) := by
    simp only [hH, hE, cpt, hUV]
  rw [along_eq]
  exact local_rank rightS rightT rightS_lt tan_right hε hball hXd
    (right_sat hR h1 h2 h3 hBB.1 hBB.2)

/-- M550。 -/
theorem m550 (hM538 : M538) : M550 := by
  unfold M550
  filter_upwards [left_case hM538, mid_case hM538, right_case hM538] with δ h1 h2 h3
  obtain ⟨ρ1, hρ1, k1⟩ := h1
  obtain ⟨ρ2, hρ2, k2⟩ := h2
  obtain ⟨ρ3, hρ3, k3⟩ := h3
  refine ⟨min ρ1 (min ρ2 ρ3), lt_min hρ1 (lt_min hρ2 hρ3), fun X hX => ⟨?_, ?_, ?_⟩⟩
  · intro _ hd
    exact k1 X hX (lt_of_lt_of_le hd (min_le_left _ _))
  · intro _ hd
    exact k2 X hX (lt_of_lt_of_le hd ((min_le_right _ _).trans (min_le_left _ _)))
  · intro _ hd
    exact k3 X hX (lt_of_lt_of_le hd ((min_le_right _ _).trans (min_le_right _ _)))

end Sphere.Work.M550
