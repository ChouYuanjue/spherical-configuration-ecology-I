import SphereWork.M544.CurveFacts

/-!
# M544：约束曲线中点的性质

`curveV M` 是 `curveU M v = v` 的最小正根，而 `curveU M 0 > 0`，由介值定理在 `[0, curveV M)` 上
`curveU M v > v`。于是中点处四个高度满足 `a > b > e > h`，两类非活跃近端边严格小于 `M`，
活跃边恰为 M534 的行集合 `{1,2,5,6}`，得到满行秩。
-/

noncomputable section
open scoped RealInnerProductSpace Topology
open Filter Finset

namespace Sphere.Work.M544
open Sphere Sphere.Tasks

/-- 编码点附近成立的性质沿整段曲线成立。 -/
theorem curve_uniform (hM538 : M538) {P : ℝ → ℝ → Prop}
    (hP : ∀ᶠ p : ℝ × ℝ in 𝓝 (codeQ, 0), P p.1 p.2) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ v, 0 ≤ v → v ≤ curveV (codeQ + δ) → P (codeQ + δ) v := by
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hP
  have h1 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), curveV (codeQ + δ) < ε :=
    (curveV_zero hM538).eventually (eventually_lt_nhds hε)
  have h2 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < ε := nhdsWithin_le_nhds (eventually_lt_nhds hε)
  filter_upwards [h1, h2, self_mem_nhdsWithin] with δ hV hδ hδ0
  intro v hv0 hvV
  have hδ0' : 0 < δ := hδ0
  have hd : dist (codeQ + δ, v) (codeQ, 0) < ε := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, add_sub_cancel_left, sub_zero,
      abs_of_pos hδ0', abs_of_nonneg hv0]
    exact max_lt hδ (lt_of_le_of_lt hvV hV)
  exact hball hd

theorem cd_continuous (M : ℝ) : Continuous (fun v => cd M v) := by
  unfold cd cr ck cb ce
  fun_prop

/-- 曲线中点处 `curveU M v > v`。 -/
theorem u_gt_v {M V : ℝ} (hqM : codeQ < M) (hV0 : 0 < V)
    (hV : V = curveV M) (hcd : ∀ v, 0 ≤ v → v ≤ V → 0 < cd M v) :
    V / 2 < curveU M (V / 2) := by
  have hM0 : 0 < M := lt_trans q_pos hqM
  have hsM := Real.sqrt_pos.mpr hM0
  set g : ℝ → ℝ := fun v => curveU M v - v with hg
  have hg0 : 0 < g 0 := by
    simp only [hg, sub_zero, curveU_eq]
    apply Real.log_pos
    rw [lt_div_iff₀ (hcd 0 le_rfl hV0.le), one_mul]
    exact cd_lt_sqrt hqM
  have hcont : ContinuousOn g (Set.Icc 0 (V / 2)) := by
    have h1 : ContinuousOn (fun v => Real.sqrt M / cd M v) (Set.Icc 0 (V / 2)) :=
      continuousOn_const.div (cd_continuous M).continuousOn
        (fun v hv => (hcd v hv.1 (by linarith [hv.2])).ne')
    have h2 : ContinuousOn (fun v => Real.log (Real.sqrt M / cd M v)) (Set.Icc 0 (V / 2)) :=
      h1.log (fun v hv => (div_pos hsM (hcd v hv.1 (by linarith [hv.2]))).ne')
    simp only [hg, curveU_eq]
    exact h2.sub continuousOn_id
  by_contra hcon
  rw [not_lt] at hcon
  have hle : g (V / 2) ≤ 0 := by simp only [hg]; linarith
  obtain ⟨v, hv, hgv⟩ := intermediate_value_Icc' (by linarith : (0 : ℝ) ≤ V / 2) hcont
    ⟨hle, hg0.le⟩
  have hv0 : v ≠ 0 := by
    rintro rfl
    exact absurd hgv hg0.ne'
  have hvpos : 0 < v := lt_of_le_of_ne hv.1 (Ne.symm hv0)
  have hmem : v ∈ {w : ℝ | 0 < w ∧ curveU M w = w} := by
    refine ⟨hvpos, ?_⟩
    simp only [hg] at hgv
    linarith
  have hinf : curveV M ≤ v := csInf_le ⟨0, fun w hw => hw.1.le⟩ hmem
  linarith [hv.2]

/-- 跨环正号项的交叉比较。 -/
theorem Qp_cross {M A B s : ℝ} (hM0 : 0 < M) (hM1 : M < 1) (hB : 1 ≤ B) (hAB : B < A)
    (hs : 0 < s) (hA2 : M * A ^ 2 < 1) (hB2 : M * B ^ 2 < 1) :
    Qp (Real.sqrt M * A) (Real.sqrt M / B) s < Qp (Real.sqrt M / A) (Real.sqrt M * B) s := by
  have hA : 0 < A := by linarith
  have hB0 : 0 < B := by linarith
  have hsM := Real.sq_sqrt hM0.le
  have hsMp := Real.sqrt_pos.mpr hM0
  have hR1 : R (Real.sqrt M * A) * R (Real.sqrt M / B) =
      Real.sqrt ((1 - M * A ^ 2) * (1 - M / B ^ 2)) := by
    rw [R_mul_R (by rw [mul_pow, hsM]; linarith)]
    congr 1
    rw [mul_pow, div_pow, hsM]
  have hR2 : R (Real.sqrt M / A) * R (Real.sqrt M * B) =
      Real.sqrt ((1 - M / A ^ 2) * (1 - M * B ^ 2)) := by
    rw [R_mul_R (by rw [div_pow, hsM, div_le_one (by positivity)]; nlinarith)]
    congr 1
    rw [mul_pow, div_pow, hsM]
  have hA1 : 1 < A := lt_of_le_of_lt hB hAB
  have hB2' : M / B ^ 2 < 1 := by
    rw [div_lt_one (by positivity)]; nlinarith
  have hkey : (1 - M * A ^ 2) * (1 - M / B ^ 2) < (1 - M / A ^ 2) * (1 - M * B ^ 2) := by
    have he : (1 - M / A ^ 2) * (1 - M * B ^ 2) - (1 - M * A ^ 2) * (1 - M / B ^ 2) =
        M * (A ^ 2 - B ^ 2) * (A ^ 2 * B ^ 2 + 1 - M * (A ^ 2 + B ^ 2)) / (A ^ 2 * B ^ 2) := by
      field_simp
      ring
    have hpos : 0 < M * (A ^ 2 - B ^ 2) * (A ^ 2 * B ^ 2 + 1 - M * (A ^ 2 + B ^ 2)) /
        (A ^ 2 * B ^ 2) := by
      apply div_pos _ (by positivity)
      apply mul_pos (mul_pos hM0 (by nlinarith))
      nlinarith [mul_nonneg (sub_nonneg.mpr (one_le_pow₀ hA1.le (n := 2)))
        (sub_nonneg.mpr (one_le_pow₀ hB (n := 2)))]
    linarith
  have hsq : Real.sqrt ((1 - M * A ^ 2) * (1 - M / B ^ 2)) <
      Real.sqrt ((1 - M / A ^ 2) * (1 - M * B ^ 2)) :=
    Real.sqrt_lt_sqrt (mul_nonneg (by linarith) (by linarith)) hkey
  unfold Qp
  rw [hR1, hR2]
  have hprod : Real.sqrt M * A * (Real.sqrt M / B) = M * (A / B) := by
    field_simp; rw [hsM]
  have hprod2 : Real.sqrt M / A * (Real.sqrt M * B) = M * (B / A) := by
    field_simp; rw [hsM]
  rw [hprod, hprod2]
  have hBA : B / A < A / B := by
    rw [div_lt_div_iff₀ hA hB0]; nlinarith
  nlinarith [mul_lt_mul_of_pos_left hBA hM0]

theorem Qp_symm (i j c : ℝ) : Qp i j c = Qp j i c := by unfold Qp; ring

/-- 曲线中点的数据。 -/
theorem facts_mid (hM534 : M534) (hM538 : M538) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), Configuration (alongCurve (codeQ + δ) (curveV (codeQ + δ) / 2)) ∧
      FullRank (alongCurve (codeQ + δ) (curveV (codeQ + δ) / 2)) ∧ codeQ + δ < 1 ∧
      HasType (alongCurve (codeQ + δ) (curveV (codeQ + δ) / 2)) C2 [2, 2, 2, 2] ∧
      RowFull (alongCurve (codeQ + δ) (curveV (codeQ + δ) / 2)) (codeQ + δ) := by
  let _ : Fintype (Srows {1, 2, 5, 6}) := Fintype.ofFinset S12 (fun p => (mem_S12 p).symm)
  have hcard : Fintype.card (Srows {1, 2, 5, 6}) = 12 := by
    rw [Fintype.card_ofFinset, card_S12]
  have hsurj := surj_full hcard hM534.2.2.2.2.1
  have hg : Tendsto (fun δ => curveV (codeQ + δ) / 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have := (curveV_zero hM538).div_const 2
    simpa using this
  have hdom := curve_uniform hM538 (P := fun M v => 0 < M ∧ 0 < cr M v ∧ 0 < cd M v)
    curve_dom
  filter_upwards [curve_point_facts hg, rows_eventually hsurj (curve_tendsto hg), M_lt_one,
    hM538.2.1, hdom, self_mem_nhdsWithin] with δ hpt hrows hM1 h538 hdomδ hδ
  have hδ0 : 0 < δ := hδ
  obtain ⟨hG, hM0, hr, hd⟩ := hpt
  set M := codeQ + δ with hMdef
  have hqM : codeQ < M := by rw [hMdef]; linarith
  obtain ⟨hV0, -, hcurve⟩ := h538
  set V := curveV M with hVdef
  obtain ⟨hcfg, -, -, -, htype⟩ := hcurve (V / 2) (by linarith) (by linarith)
  have huv := u_gt_v hqM hV0 hVdef (fun v h0 h1 => (hdomδ v h0 h1).2.2)
  set p := cpt M (V / 2) with hp
  have hX : alongCurve M (V / 2) = ring8 (hA p) (hB p) (hH p) (hE p) (hC p) (hS p) :=
    along_eq M (V / 2)
  obtain ⟨c1, c2⟩ := curve_contacts hG hM0 hr hd
  have hah : hA p * hH p = M := hAH p hM0.le
  have hbe : hB p * hE p = M := hBE p hM0.le
  set A := Real.exp (curveU M (V / 2)) with hAdef
  set B := Real.exp (V / 2) with hBdef
  have hB1 : 1 < B := by rw [hBdef]; exact Real.one_lt_exp_iff.mpr (by linarith)
  have hBA : B < A := Real.exp_lt_exp.mpr huv
  have hsM := Real.sqrt_pos.mpr hM0
  have ha : hA p = Real.sqrt M * A := rfl
  have hb : hB p = Real.sqrt M * B := rfl
  have he : hE p = Real.sqrt M / B := by
    simp only [hE, hp, cpt, Real.exp_neg, div_eq_mul_inv, hBdef]
  have hh : hH p = Real.sqrt M / A := by
    simp only [hH, hp, cpt, Real.exp_neg, div_eq_mul_inv, hAdef]
  have hHA : hH p < hA p := by
    rw [hh, ha, div_lt_iff₀ (by linarith)]
    have h1 : 1 < A * A := by nlinarith
    calc Real.sqrt M = Real.sqrt M * 1 := (mul_one _).symm
      _ < Real.sqrt M * (A * A) := mul_lt_mul_of_pos_left h1 hsM
      _ = Real.sqrt M * A * A := by ring
  have hEB : hE p < hB p := by
    rw [he, hb, div_lt_iff₀ (by linarith)]
    have h1 : 1 < B * B := by nlinarith
    calc Real.sqrt M = Real.sqrt M * 1 := (mul_one _).symm
      _ < Real.sqrt M * (B * B) := mul_lt_mul_of_pos_left h1 hsM
      _ = Real.sqrt M * B * B := by ring
  have hA1 : hA p ^ 2 < 1 := by linarith [hG.ua]
  have hB1' : hB p ^ 2 < 1 := by linarith [hG.ub]
  have h1 : Qp (hA p) (hB p) (hC p) < M := by
    have e1 := Qp_lt hG.ph hHA hA1 hG.pb hG.pc.le
    have e2 := Qp_lt hG.pe hEB hB1' hG.ph hG.pc.le
    rw [Qp_symm (hB p), Qp_symm (hE p)] at e2
    linarith [c1]
  have h4 : Qp (hA p) (hE p) (hS p) < M := by
    have hsq := Real.sq_sqrt hM0.le
    have hA2 : M * A ^ 2 < 1 := by
      have := hG.ua; rw [ha, mul_pow, hsq] at this; linarith
    have hB2 : M * B ^ 2 < 1 := by
      have := hG.ub; rw [hb, mul_pow, hsq] at this; linarith
    have e := Qp_cross hM0 (by linarith) hB1.le hBA hG.ps hA2 hB2
    rw [← ha, ← he, ← hh, ← hb] at e
    linarith [c2]
  rw [hX] at hcfg htype hrows ⊢
  exact ⟨hcfg, fullRank_ring8 hG, hM1, htype (by linarith) (by linarith),
    rowFull_of (hrows hG.norm) (actS_B hG hah hbe c2 c1) (actA_B hG hM0 h1 h4)⟩

end Sphere.Work.M544
