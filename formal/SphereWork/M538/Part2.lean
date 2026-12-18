import SphereWork.M538.CurvePts
import SphereWork.M538.TypeR

/-!
# M538：曲线段的可行性与三种完整群

对小的正放宽量，`curveV` 是 `curveU M v = v` 的最小正根；曲线段上每点都是互异的单位
点组且最大内积不超过 `M`。左端 `b = e, θ = π/4` 为 `C₂ᵥ`，右端 `a = b, h = e` 为 `D₂`，
开区间内 `a > b > e > h` 只剩主轴半转。
-/

noncomputable section
open Filter Topology

namespace Sphere.Work.M538
open Sphere Sphere.Tasks

theorem curveV_tendsto_zero :
    Tendsto (fun δ => curveV (codeQ + δ)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have h2 : Tendsto (fun δ : ℝ => δ) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have h := curveV_tendsto.mul h2
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
  field_simp

/-- 编码点附近成立的性质沿整段曲线成立。 -/
theorem curve_eventually {P : ℝ → ℝ → Prop}
    (hP : ∀ᶠ p : ℝ × ℝ in 𝓝 (codeQ, 0), P p.1 p.2) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ v, 0 ≤ v → v ≤ curveV (codeQ + δ) → P (codeQ + δ) v := by
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hP
  have h1 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), curveV (codeQ + δ) < ε :=
    curveV_tendsto_zero.eventually (eventually_lt_nhds hε)
  have h2 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < ε := nhdsWithin_le_nhds (eventually_lt_nhds hε)
  have h3 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ := self_mem_nhdsWithin
  filter_upwards [h1, h2, h3] with δ hV hδ hδ0
  intro v hv0 hvV
  have hd : dist (codeQ + δ, v) (codeQ, 0) < ε := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, add_sub_cancel_left, sub_zero,
      abs_of_pos hδ0, abs_of_nonneg hv0]
    exact max_lt hδ (lt_of_le_of_lt hvV hV)
  exact hball hd

/-- 曲线点的内积上界（`u ≥ v ≥ 0` 时）。 -/
theorem maxLe_cpt {M v : ℝ}
    (hG : Good (hA (cpt M v)) (hB (cpt M v)) (hH (cpt M v)) (hE (cpt M v))
      (hC (cpt M v)) (hS (cpt M v)))
    (hM : 0 < M) (hr : 0 < cr M v) (hd : 0 < cd M v) (hv : 0 ≤ v) (hu : v ≤ curveU M v) :
    MaxLe (alongCurve M v) M := by
  obtain ⟨c1, c2⟩ := curve_contacts hG hM hr hd
  have hah : hA (cpt M v) * hH (cpt M v) = M := hAH (cpt M v) hM.le
  have hbe : hB (cpt M v) * hE (cpt M v) = M := hBE (cpt M v) hM.le
  have hab : M ≤ hA (cpt M v) * hB (cpt M v) := by
    rw [hAB _ hM.le]
    have : (1 : ℝ) ≤ Real.exp (curveU M v + v) := Real.one_le_exp (by linarith)
    simp only [cpt]
    nlinarith
  rw [along_eq]
  exact maxLe_ring8 hG hah hbe ((mono_cos hG hah hbe hab).trans c1.le)
    ((mono_sin hG hah hbe (hB_le_hA hu)).trans c2.le) c2.le c1.le

/-- 第二部分。 -/
theorem part2 : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
    0 < curveV (codeQ + δ) ∧ curveU (codeQ + δ) (curveV (codeQ + δ)) = curveV (codeQ + δ) ∧
    ∀ v, 0 ≤ v → v ≤ curveV (codeQ + δ) →
      Configuration (alongCurve (codeQ + δ) v) ∧ MaxLe (alongCurve (codeQ + δ) v) (codeQ + δ) ∧
      (v = 0 → HasType (alongCurve (codeQ + δ) v) C2v [4, 2, 2]) ∧
      (v = curveV (codeQ + δ) → HasType (alongCurve (codeQ + δ) v) D2 [4, 4]) ∧
      (0 < v → v < curveV (codeQ + δ) → HasType (alongCurve (codeQ + δ) v) C2 [2, 2, 2, 2]) := by
  obtain ⟨η, hη, hb⟩ := box_exists (show (0 : ℝ) < 1 / 2 by norm_num)
  have hgood := curve_eventually (P := fun M v => Good (hA (cpt M v)) (hB (cpt M v))
    (hH (cpt M v)) (hE (cpt M v)) (hC (cpt M v)) (hS (cpt M v)) ∧ 0 < M ∧ 0 < cr M v ∧
    0 < cd M v) (curve_good.and curve_dom)
  filter_upwards [root_spec (by norm_num) le_rfl hη hb, hgood] with δ hroot hgd
  obtain ⟨hV0, hVη, hgV, -, -, hMbox⟩ := hroot
  set M := codeQ + δ with hMdef
  set V := curveV M with hVdef
  have hanti := g_strictAnti (by norm_num) hb hMbox
  have hUV : curveU M V = V := by simp only [gfun] at hgV; linarith
  have hlt : ∀ v, 0 ≤ v → v < V → v < curveU M v := by
    intro v hv0 hvV
    have := hanti ⟨hv0, hvV.trans hVη⟩ ⟨hV0.le, hVη⟩ hvV
    simp only [gfun] at this; linarith
  refine ⟨hV0, hUV, fun v hv0 hvV => ?_⟩
  obtain ⟨hG, hM0, hcr, hcd⟩ := hgd v hv0 hvV
  have hu : v ≤ curveU M v := by
    rcases hvV.lt_or_eq with h | h
    · exact (hlt v hv0 h).le
    · rw [h, hUV]
  obtain ⟨c1, c2⟩ := curve_contacts hG hM0 hcr hcd
  set p := cpt M v with hpdef
  have hp1 : p.1 = M := rfl
  have hp2 : p.2.1 = curveU M v := rfl
  have hp3 : p.2.2.1 = v := rfl
  have hX : alongCurve M v = ring8 (hA p) (hB p) (hH p) (hE p) (hC p) (hS p) := along_eq M v
  refine ⟨by rw [hX]; exact hG.config, maxLe_cpt hG hM0 hcr hcd hv0 hu, ?_, ?_, ?_⟩
  · -- 左端
    rintro rfl
    have hu0 : 0 < curveU M 0 := hlt 0 le_rfl hV0
    have hbe : hE p = hB p := by simp [hE, hB, hpdef, cpt]
    have hcs : hS p = hC p := by
      have e1 := c1; have e2 := c2
      rw [hbe] at e1
      unfold Qp at e1 e2
      have hRh := hG.Rh; have hRb := hG.Rb
      have : R (hH p) * R (hB p) * (hC p - hS p) = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h (mul_pos hRh hRb).ne'
      · linarith
    rw [hX, hbe, hcs]
    have hG' := hG
    rw [hbe, hcs] at hG'
    refine type_left hG' ?_ ?_
    · unfold hH hA
      exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by rw [hp2]; linarith))
        (Real.sqrt_pos.mpr hM0)
    · exact hB_lt_hA hM0 (by rw [hp2, hp3]; exact hu0)
  · -- 右端
    intro hvV'
    have hAB' : hA p = hB p := by
      simp only [hA, hB, hp2, hp3]; rw [hvV', hUV]
    have hHE : hH p = hE p := by
      simp only [hH, hE, hp2, hp3]; rw [hvV', hUV]
    rw [hX, ← hAB', ← hHE]
    have hG' := hG
    rw [← hAB', ← hHE] at hG'
    refine type_right hG' ?_
    unfold hH hA
    exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by rw [hp2]; linarith [hu, hvV' ▸ hV0]))
      (Real.sqrt_pos.mpr hM0)
  · -- 开区间
    intro hv0' hvV'
    have huv := hlt v hv0 hvV'
    rw [hX]
    refine type_mid hG (hB_lt_hA hM0 (by rw [hp2, hp3]; exact huv)) ?_ ?_
    · unfold hE hB
      exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by rw [hp3]; linarith))
        (Real.sqrt_pos.mpr hM0)
    · unfold hH hE
      exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by rw [hp2, hp3]; linarith))
        (Real.sqrt_pos.mpr hM0)

end Sphere.Work.M538
