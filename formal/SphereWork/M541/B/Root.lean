import SphereWork.M541.B.Curve
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# M541（B）：曲线端点的根与斜率

`curveU M 0` 在 `M = q` 处的导数为 `eightL`。`g M v = curveU M v - v` 在编码点附近对 `v`
的导数接近 `-1`，故在 `[0, η)` 上严格递减；`g (q + δ) 0 ≈ eightL·δ > 0`，由介值定理得唯一根，
它就是 `curveV (q + δ)`，并且 `curveV (q + δ)/δ → eightL`。
本文件复制自本人已合并的 `SphereWork/M538/` 同名文件（PR #820）。
-/

noncomputable section
open Filter Topology

namespace Sphere.Work.M541.B
open Sphere Sphere.Tasks

/-! ## 端点斜率 -/

theorem eightL_eq : eightL = (5 - 7 * codeQ) / (2 * codeQ) := by
  have ht := sqrt2_sq
  have hq := q_mul
  have hqpos := q_pos
  have htpos : 0 < Real.sqrt 2 := by positivity
  unfold eightL eightK
  field_simp
  linear_combination (Real.sqrt 2 + 3) * hq + (-2 * codeQ) * ht

theorem slope_val {r q : ℝ} (hr : 0 < r) (hr2 : r ^ 2 = q) (hP : 7 * q ^ 2 + 2 * q - 1 = 0) :
    (1 / (2 * r) * r - r * ((2 * (q * (r + r) / (1 + q)) * (r * (3 + q) / (1 + q) ^ 2) - 2) /
      (2 * (q * (r + r) / (1 + q) + r)) - r * (3 + q) / (1 + q) ^ 2)) / r ^ 2 / (r / r) =
      (5 - 7 * q) / (2 * q) := by
  subst hr2
  have h1 : (0:ℝ) < 1 + r ^ 2 := by positivity
  field_simp
  linear_combination (3 * r ^ 4 + 5 * r ^ 2 + 2) * hP

/-- `curveU (·) 0` 在编码处的导数。 -/
theorem hasDerivAt_curveU_M : HasDerivAt (fun M => curveU M 0) eightL codeQ := by
  have hq := q_pos
  have h1 : (1 + codeQ) ≠ 0 := by positivity
  have hfun : (fun M => curveU M 0) = fun M => Real.log (Real.sqrt M /
      (Real.sqrt ((M * (Real.sqrt M + Real.sqrt M) / (1 + M)) ^ 2 + 1 - Real.sqrt M ^ 2 -
        Real.sqrt M ^ 2) - M * (Real.sqrt M + Real.sqrt M) / (1 + M))) := by
    funext M; rw [curveU_eq, cd, cr, ck, cb_zero, ce_zero]
  have hCq : (codeQ * (Real.sqrt codeQ + Real.sqrt codeQ) / (1 + codeQ)) ^ 2 + 1 -
      Real.sqrt codeQ ^ 2 - Real.sqrt codeQ ^ 2 =
      (codeQ * (Real.sqrt codeQ + Real.sqrt codeQ) / (1 + codeQ) + Real.sqrt codeQ) ^ 2 := by
    have h := cr_q0
    rw [cr, ck, cb_zero, ce_zero] at h
    exact h
  have hr : 0 < Real.sqrt codeQ := sqrt_q_pos
  have hr2 : Real.sqrt codeQ ^ 2 = codeQ := sq_sqrt_q
  have hP := q_poly
  have hk0 : 0 < codeQ * (Real.sqrt codeQ + Real.sqrt codeQ) / (1 + codeQ) := by positivity
  have hs : HasDerivAt (fun M => Real.sqrt M) (1 / (2 * Real.sqrt codeQ)) codeQ :=
    Real.hasDerivAt_sqrt hq.ne'
  have hK : HasDerivAt (fun M => M * (Real.sqrt M + Real.sqrt M) / (1 + M))
      (Real.sqrt codeQ * (3 + codeQ) / (1 + codeQ) ^ 2) codeQ := by
    have h := ((hasDerivAt_id' codeQ).mul (hs.add hs)).div ((hasDerivAt_id' codeQ).const_add 1) h1
    refine h.congr_deriv ?_
    simp only [Pi.mul_apply, Pi.add_apply]
    generalize Real.sqrt codeQ = r at hr hr2 ⊢
    rw [← hr2]
    field_simp
    ring
  have hC : HasDerivAt (fun M => (M * (Real.sqrt M + Real.sqrt M) / (1 + M)) ^ 2 + 1 -
      Real.sqrt M ^ 2 - Real.sqrt M ^ 2)
      (2 * (codeQ * (Real.sqrt codeQ + Real.sqrt codeQ) / (1 + codeQ)) *
        (Real.sqrt codeQ * (3 + codeQ) / (1 + codeQ) ^ 2) - 2) codeQ := by
    have h := (((hK.pow 2).add_const 1).sub (hs.pow 2)).sub (hs.pow 2)
    refine h.congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
    field_simp
    ring
  have hne : (codeQ * (Real.sqrt codeQ + Real.sqrt codeQ) / (1 + codeQ)) ^ 2 + 1 -
      Real.sqrt codeQ ^ 2 - Real.sqrt codeQ ^ 2 ≠ 0 := by rw [hCq]; positivity
  have hsq : Real.sqrt ((codeQ * (Real.sqrt codeQ + Real.sqrt codeQ) / (1 + codeQ)) ^ 2 + 1 -
      Real.sqrt codeQ ^ 2 - Real.sqrt codeQ ^ 2) =
      codeQ * (Real.sqrt codeQ + Real.sqrt codeQ) / (1 + codeQ) + Real.sqrt codeQ := by
    rw [hCq, Real.sqrt_sq (by positivity)]
  have hD : HasDerivAt (fun M => Real.sqrt ((M * (Real.sqrt M + Real.sqrt M) / (1 + M)) ^ 2 + 1 -
      Real.sqrt M ^ 2 - Real.sqrt M ^ 2) - M * (Real.sqrt M + Real.sqrt M) / (1 + M))
      ((2 * (codeQ * (Real.sqrt codeQ + Real.sqrt codeQ) / (1 + codeQ)) *
        (Real.sqrt codeQ * (3 + codeQ) / (1 + codeQ) ^ 2) - 2) /
        (2 * (codeQ * (Real.sqrt codeQ + Real.sqrt codeQ) / (1 + codeQ) + Real.sqrt codeQ)) -
        Real.sqrt codeQ * (3 + codeQ) / (1 + codeQ) ^ 2) codeQ := by
    have h := (hC.sqrt hne).sub hK
    refine h.congr_deriv ?_
    rw [hsq]
  have hDq : Real.sqrt ((codeQ * (Real.sqrt codeQ + Real.sqrt codeQ) / (1 + codeQ)) ^ 2 + 1 -
      Real.sqrt codeQ ^ 2 - Real.sqrt codeQ ^ 2) -
      codeQ * (Real.sqrt codeQ + Real.sqrt codeQ) / (1 + codeQ) = Real.sqrt codeQ := by
    rw [hsq]; ring
  have hU := (hs.div hD (by rw [hDq]; exact hr.ne')).log
    (by simp only [Pi.div_apply]; rw [hDq]; positivity)
  rw [hfun]
  refine hU.congr_deriv ?_
  simp only [Pi.div_apply]
  rw [hDq, eightL_eq]
  generalize Real.sqrt codeQ = r at hr hr2 ⊢
  exact slope_val hr hr2 hP

/-! ## 根 -/

/-- `g M v = curveU M v - v`。 -/
def gfun (M v : ℝ) : ℝ := curveU M v - v

theorem eightL_pos : 0 < eightL := by
  rw [eightL_eq]
  have := q_bounds
  apply div_pos <;> linarith

theorem eightL_gt_one : 1 < eightL := by
  rw [eightL_eq, lt_div_iff₀ (by linarith [q_pos])]
  have := q_bounds
  linarith

/-- 编码点附近的方框。 -/
def Box (ε η : ℝ) : Prop :=
  ∀ M v, |M - codeQ| < η → |v| < η → 0 < M ∧ 0 < cr M v ∧ 0 < cd M v ∧ |du M v| < ε

theorem g_hasDerivAt {ε η M v : ℝ} (hb : Box ε η) (hM : |M - codeQ| < η) (hv : |v| < η) :
    HasDerivAt (fun v => gfun M v) (du M v - 1) v := by
  obtain ⟨h0, h1, h2, -⟩ := hb M v hM hv
  exact (hasDerivAt_cu h0 h1.ne' h2.ne').sub (hasDerivAt_id' v)

/-- 中值定理给出的两侧斜率界。 -/
theorem g_slope {ε η M x y : ℝ} (hb : Box ε η) (hM : |M - codeQ| < η) (hx : 0 ≤ x)
    (hxy : x < y) (hy : y < η) :
    (1 - ε) * (y - x) < gfun M x - gfun M y ∧ gfun M x - gfun M y < (1 + ε) * (y - x) := by
  have hin : ∀ t ∈ Set.Icc x y, |t| < η := by
    intro t ht; rw [abs_lt]; constructor <;> linarith [ht.1, ht.2]
  have hcont : ContinuousOn (fun v => gfun M v) (Set.Icc x y) := fun t ht =>
    (g_hasDerivAt hb hM (hin t ht)).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope (fun v => gfun M v) (fun v => du M v - 1)
    hxy hcont (fun t ht => g_hasDerivAt hb hM (hin t (Set.Ioo_subset_Icc_self ht)))
  have hcb := (hb M c hM (hin c (Set.Ioo_subset_Icc_self hc))).2.2.2
  rw [abs_lt] at hcb
  have hyx : 0 < y - x := by linarith
  have key : gfun M x - gfun M y = (1 - du M c) * (y - x) := by
    rw [eq_div_iff hyx.ne'] at hceq
    linarith
  rw [key]
  constructor <;> nlinarith

theorem g_strictAnti {ε η M : ℝ} (hε : ε < 1) (hb : Box ε η) (hM : |M - codeQ| < η) :
    StrictAntiOn (fun v => gfun M v) (Set.Ico 0 η) := by
  intro x hx y hy hxy
  have := (g_slope hb hM hx.1 hxy hy.2).1
  have : 0 < (1 - ε) * (y - x) := mul_pos (by linarith) (by linarith)
  simp only
  linarith

theorem box_exists {ε : ℝ} (hε : 0 < ε) : ∃ η > 0, Box ε η := du_box hε

/-- 根的存在与位置。 -/
theorem root_spec {ε η : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 2) (hη : 0 < η) (hb : Box ε η) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < curveV (codeQ + δ) ∧ curveV (codeQ + δ) < η ∧
      gfun (codeQ + δ) (curveV (codeQ + δ)) = 0 ∧
      (eightL - ε) / (1 + ε) * δ < curveV (codeQ + δ) ∧
      curveV (codeQ + δ) < (eightL + ε) / (1 - ε) * δ ∧
      |codeQ + δ - codeQ| < η := by
  have hL := eightL_pos
  have hslope := hasDerivAt_curveU_M.tendsto_slope_zero_right
  rw [curveU_q0] at hslope
  have h1 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), |δ⁻¹ • (curveU (codeQ + δ) 0 - 0) - eightL| < ε := by
    have := (Metric.tendsto_nhds.mp hslope) ε hε0
    filter_upwards [this] with δ hδ
    rwa [Real.dist_eq] at hδ
  have h2 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < η / (2 * (eightL + 1)) := by
    have : (0 : ℝ) < η / (2 * (eightL + 1)) := by positivity
    exact nhdsWithin_le_nhds (eventually_lt_nhds this)
  have h3 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ := self_mem_nhdsWithin
  filter_upwards [h1, h2, h3] with δ hδ1 hδ2 hδ3
  set M := codeQ + δ with hMdef
  have hw : 2 * (eightL + 1) * δ < η := by
    rw [lt_div_iff₀ (by positivity)] at hδ2; linarith
  have hMbox : |M - codeQ| < η := by
    rw [hMdef, add_sub_cancel_left, abs_of_pos hδ3]; nlinarith
  -- `g M 0` 的位置
  have ha0 : (eightL - ε) * δ < gfun M 0 ∧ gfun M 0 < (eightL + ε) * δ := by
    rw [smul_eq_mul, sub_zero, abs_lt] at hδ1
    have e1 : gfun M 0 = curveU M 0 := by simp [gfun]
    rw [e1]
    constructor
    · have := hδ1.1
      have h := mul_lt_mul_of_pos_right (show eightL - ε < δ⁻¹ * curveU M 0 by linarith) hδ3
      rwa [mul_comm δ⁻¹, mul_assoc, inv_mul_cancel₀ hδ3.ne', mul_one] at h
    · have h := mul_lt_mul_of_pos_right (show δ⁻¹ * curveU M 0 < eightL + ε by linarith) hδ3
      rwa [mul_comm δ⁻¹, mul_assoc, inv_mul_cancel₀ hδ3.ne', mul_one] at h
  set w := 2 * (eightL + 1) * δ with hwdef
  have hw0 : 0 < w := by positivity
  have hgw : gfun M w < 0 := by
    have := (g_slope hb hMbox le_rfl hw0 hw).1
    nlinarith [ha0.2]
  have hg0 : 0 < gfun M 0 := by
    have := eightL_gt_one
    have : 0 < (eightL - ε) * δ := mul_pos (by linarith) hδ3
    linarith [ha0.1]
  have hin : ∀ t ∈ Set.Icc 0 w, |t| < η := by
    intro t ht; rw [abs_lt]; constructor <;> linarith [ht.1, ht.2]
  have hcont : ContinuousOn (fun v => gfun M v) (Set.Icc 0 w) := fun t ht =>
    (g_hasDerivAt hb hMbox (hin t ht)).continuousAt.continuousWithinAt
  obtain ⟨V, hV, hgV0⟩ := intermediate_value_Icc' hw0.le hcont ⟨hgw.le, hg0.le⟩
  have hgV : gfun M V = 0 := hgV0
  have hV0 : 0 < V := by
    rcases hV.1.eq_or_lt with h | h
    · rw [← h] at hgV; linarith
    · exact h
  have hVη : V < η := lt_of_le_of_lt hV.2 hw
  have hanti := g_strictAnti (by linarith) hb hMbox
  -- `V` 是最小正根
  have hcurve : curveV M = V := by
    apply IsLeast.csInf_eq
    refine ⟨⟨hV0, by simp only [gfun] at hgV; linarith⟩, ?_⟩
    rintro v ⟨hv0, hv⟩
    by_contra hlt
    rw [not_le] at hlt
    have := hanti ⟨hv0.le, hlt.trans hVη⟩ ⟨hV0.le, hVη⟩ hlt
    simp only [gfun] at this hgV
    linarith
  have hsl := g_slope hb hMbox le_rfl hV0 hVη
  rw [sub_zero, hgV, sub_zero] at hsl
  rw [hcurve]
  refine ⟨hV0, hVη, hgV, ?_, ?_, hMbox⟩
  · rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
    nlinarith [ha0.1, hsl.2]
  · rw [div_mul_eq_mul_div, lt_div_iff₀ (by linarith)]
    nlinarith [ha0.2, hsl.1]

/-- `curveV (q + δ)/δ → eightL`。 -/
theorem curveV_tendsto :
    Tendsto (fun δ => curveV (codeQ + δ) / δ) (𝓝[>] (0 : ℝ)) (𝓝 eightL) := by
  have hL := eightL_pos
  rw [Metric.tendsto_nhds]
  intro ε' hε'
  set ε := min (1 / 2) (ε' / (4 * (eightL + 1))) with hεdef
  have hε0 : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε1 : ε ≤ 1 / 2 := min_le_left _ _
  have hε2 : ε ≤ ε' / (4 * (eightL + 1)) := min_le_right _ _
  obtain ⟨η, hη, hb⟩ := box_exists hε0
  have h3 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ := self_mem_nhdsWithin
  filter_upwards [root_spec hε0 hε1 hη hb, h3] with δ hδ hδ0
  obtain ⟨-, -, -, hlo, hhi, -⟩ := hδ
  rw [Real.dist_eq, abs_lt]
  have hε4 : ε * (4 * (eightL + 1)) ≤ ε' := by rwa [le_div_iff₀ (by positivity)] at hε2
  constructor
  · rw [lt_sub_iff_add_lt, lt_div_iff₀ hδ0]
    have : (eightL - ε) / (1 + ε) ≥ eightL - ε * (eightL + 1) := by
      rw [ge_iff_le, le_div_iff₀ (by linarith)]
      nlinarith [mul_nonneg (sq_nonneg ε) (by linarith : (0:ℝ) ≤ eightL + 1)]
    nlinarith
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ hδ0]
    have : (eightL + ε) / (1 - ε) ≤ eightL + 2 * ε * (eightL + 1) := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith [mul_nonneg (mul_nonneg hε0.le (by linarith : (0:ℝ) ≤ eightL + 1))
        (by linarith : (0:ℝ) ≤ 1 - 2 * ε)]
    nlinarith

end Sphere.Work.M541.B
