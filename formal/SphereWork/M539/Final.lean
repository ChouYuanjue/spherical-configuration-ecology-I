import SphereWork.M539.CaseCurve

/-!
# M539：三种约束极小者

`curveCoef 2 s = q²K²σ(s)/2`，`heightCoef = qα(s)/2`。由 M536 的符号刻画：
`s < T₁` 时 `σ, α < 0`，曲线能量严格递减，最低者在右端；`T₁ < s < T₂` 时 `σ > 0 > α`，
最低者在左端；`s > T₂` 时 `α > 0`，由 M535 的扭转系数为正，最低者是正方反棱柱。
-/

noncomputable section
open Filter Topology

namespace Sphere.Work.M539
open Sphere Sphere.Tasks

/-- 曲线端点的两种情形。 -/
theorem case_curve (hM538 : M538) {s : ℝ} (hs : 0 < s) (hH : heightCoef (softExp s) codeQ < 0)
    (hc : curveCoef 2 s ≠ 0) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ X : Points 8, Configuration X →
      (capMin (softExp s) (codeQ + δ) X ↔ shape X = shape (alongCurve (codeQ + δ)
        (if curveCoef 2 s < 0 then curveV (codeQ + δ) else 0))) := by
  obtain ⟨hT, hP2, hP3⟩ := hM538
  obtain ⟨r, hr, hmono, hanti⟩ := curve_mono (s := s)
  have hV := curveV_to_zero hT
  have e1 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), curveV (codeQ + δ) < r := hV.eventually (eventually_lt_nhds hr)
  have e2 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < r := nhdsWithin_le_nhds (eventually_lt_nhds hr)
  have e3 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ := self_mem_nhdsWithin
  have e4 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < 1 / 2 :=
    nhdsWithin_le_nhds (eventually_lt_nhds (by norm_num))
  filter_upwards [hP2, e1, e2, e3, e4, hP3 1 (softExp s) (spec_softExp hs) hH] with δ hp2 hV1 hδ1
    hδ0 hδ4 hp3
  obtain ⟨hV0, -, hfeas⟩ := hp2
  have hMq : |codeQ + δ - codeQ| < r := by rw [add_sub_cancel_left, abs_of_pos hδ0]; exact hδ1
  have hM1 : codeQ + δ < 1 := by linarith [q_bounds.2]
  set V := curveV (codeQ + δ) with hVdef
  set w := (if curveCoef 2 s < 0 then V else 0) with hwdef
  have hw : w ∈ Set.Icc 0 V := by
    rw [hwdef]; split_ifs
    · exact ⟨hV0.le, le_rfl⟩
    · exact ⟨le_rfl, hV0.le⟩
  obtain ⟨hcfgw, hmaxw, -⟩ := hfeas w hw.1 hw.2
  -- 正向
  have fwd : ∀ X : Points 8, capMin (softExp s) (codeQ + δ) X →
      shape X = shape (alongCurve (codeQ + δ) w) := by
    intro X hXmin
    obtain ⟨v, hv0, hvV, hshape⟩ := hp3 X hXmin
    have hle := hXmin.2.2 _ hcfgw hmaxw
    rw [energy_shape (softExp s) hshape] at hle
    have hvw : v = w := by
      by_contra hne
      rw [hwdef] at hne hle
      split_ifs at hne hle with hneg
      · have hlt : v < V := lt_of_le_of_ne hvV hne
        have := hanti hneg (codeQ + δ) V hMq hV0 hV1 ⟨hv0, hvV⟩ ⟨hV0.le, le_rfl⟩ hlt
        linarith
      · have hpos : 0 < curveCoef 2 s := lt_of_le_of_ne (not_lt.mp hneg) (Ne.symm hc)
        have hlt : 0 < v := lt_of_le_of_ne hv0 (Ne.symm hne)
        have := hmono hpos (codeQ + δ) V hMq hV0 hV1 ⟨le_rfl, hV0.le⟩ ⟨hv0, hvV⟩ hlt
        linarith
    rw [hshape, hvw]
  intro X _
  constructor
  · exact fwd X
  · intro hXs
    obtain ⟨Z, hZ⟩ := capMin_exists (cont_softExp s) hM1 hcfgw hmaxw
    exact capMin_shape hZ ((fwd Z hZ).trans hXs.symm)

/-- 第二部分。 -/
theorem part2 (hM535 : M535) (hM536 : M536) (hM537 : M537) (hM538 : M538) :
    ∀ s : ℝ, 0 < s → s ≠ eightT1 → s ≠ eightT2 →
      ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ X : Points 8, Configuration X →
        (capMin (softExp s) (codeQ + δ) X ↔ shape X = shape
          (if s < eightT1 then alongCurve (codeQ + δ) (curveV (codeQ + δ))
           else if s < eightT2 then alongCurve (codeQ + δ) 0 else antiprism (codeQ + δ))) := by
  intro s hs h1 h2
  obtain ⟨-, hT1, hT2, -, -, -, hsign⟩ := hM536
  have hT12 : eightT1 < eightT2 := by linarith
  obtain ⟨hσneg, hσzero, hαneg, hαzero⟩ := hsign s hs
  have hq := q_bounds
  have hK0 : 0 < eightK := by unfold eightK; positivity
  have hcoef : curveCoef 2 s = codeQ ^ 2 * eightK ^ 2 / 2 * eightSigma s := part1 s
  have hq0 : 0 < codeQ := q_pos
  have hfac : 0 < codeQ ^ 2 * eightK ^ 2 / 2 := by positivity
  have hHα : heightCoef (softExp s) codeQ = eightAlpha s * codeQ / 2 := by
    unfold eightAlpha; field_simp
  rcases lt_or_gt_of_ne h1 with hlt1 | hgt1
  · -- `s < T₁`
    have hσ : eightSigma s < 0 := hσneg.mpr hlt1
    have hα : eightAlpha s < 0 := hαneg.mpr (hlt1.trans hT12)
    have hH : heightCoef (softExp s) codeQ < 0 := by rw [hHα]; nlinarith
    have hc : curveCoef 2 s < 0 := by rw [hcoef]; nlinarith
    filter_upwards [case_curve hM538 hs hH hc.ne] with δ hδ X hX
    have := hδ X hX
    simp only [hc, ↓reduceIte] at this
    simp only [hlt1, ↓reduceIte]
    exact this
  · rcases lt_or_gt_of_ne h2 with hlt2 | hgt2
    · -- `T₁ < s < T₂`
      have hσ : 0 < eightSigma s := by
        rcases lt_trichotomy (eightSigma s) 0 with h | h | h
        · exact absurd (hσneg.mp h) (not_lt.mpr hgt1.le)
        · exact absurd (hσzero.mp h) h1
        · exact h
      have hα : eightAlpha s < 0 := hαneg.mpr hlt2
      have hH : heightCoef (softExp s) codeQ < 0 := by rw [hHα]; nlinarith
      have hc : 0 < curveCoef 2 s := by rw [hcoef]; positivity
      filter_upwards [case_curve hM538 hs hH hc.ne'] with δ hδ X hX
      have := hδ X hX
      have hn : ¬ curveCoef 2 s < 0 := not_lt.mpr hc.le
      have hn1 : ¬ s < eightT1 := not_lt.mpr hgt1.le
      simp only [hn, ↓reduceIte] at this
      simp only [hn1, hlt2, ↓reduceIte]
      exact this
    · -- `s > T₂`
      have hα : 0 < eightAlpha s := by
        rcases lt_trichotomy (eightAlpha s) 0 with h | h | h
        · exact absurd (hαneg.mp h) (not_lt.mpr hgt2.le)
        · exact absurd (hαzero.mp h) h2
        · exact h
      have hH : 0 < heightCoef (softExp s) codeQ := by
        rw [hHα]; exact div_pos (mul_pos hα hq0) two_pos
      have hγ : 0 < eightGamma s := (hM535 s hs).2.1
      filter_upwards [case_pos hM537 hs hH hγ] with δ hδ X hX
      have hn1 : ¬ s < eightT1 := not_lt.mpr (hT12.trans hgt2).le
      have hn2 : ¬ s < eightT2 := not_lt.mpr hgt2.le
      simp only [hn1, hn2, ↓reduceIte]
      exact hδ X hX

end Sphere.Work.M539
