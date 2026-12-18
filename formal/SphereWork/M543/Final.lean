import SphereWork.M543.Facts

/-!
# M543：八点单指数的有限罚项延拓

固定正原指数 `s`（不等于两个临界值）与罚项常数 `c`。对足够小的放宽量，按 `s` 与临界值的位置
取约束曲线右端、左端或反棱柱作为约束极小者 `Z`（M539），其上有正接触乘子（M542）；
活跃接触行的秩由 M534 转移而来，满行秩或满列秩。再由一般的有限罚项延拓（M501、M507、M509、M512），
对足够大的罚项指数得到唯一非退化的全局最低全等类，且类型与 `Z` 相同（类型来自 M538，反棱柱来自 M501 与 M534）。
-/

noncomputable section
open scoped RealInnerProductSpace Topology
open Filter

namespace Sphere.Work.M543
open Sphere Sphere.Tasks

theorem softExp_deriv {s : ℝ} (hs : s ≠ 0) (t : ℝ) :
    HasDerivAt (softExp s) (Real.exp (s * t)) t := by
  have h := (((hasDerivAt_id t).const_mul s).exp.sub_const 1).div_const s
  refine h.congr_deriv ?_
  simp only [id, mul_one]
  field_simp

theorem softExp_deriv2 (s t : ℝ) :
    HasDerivAt (fun t => Real.exp (s * t)) (s * Real.exp (s * t)) t := by
  have h := ((hasDerivAt_id t).const_mul s).exp
  refine h.congr_deriv ?_
  simp only [id, mul_one]
  ring

theorem softExp_contDiff (s : ℝ) : ContDiff ℝ 2 (softExp s) := by
  unfold softExp
  fun_prop

/-- 定理 M543。 -/
theorem m543 (hM501 : M501) (hM507 : M507) (hM509 : M509) (hM512 : M512) (hM534 : M534)
    (hM538 : M538) (hM539 : M539) (hM542 : M542) : M543 := by
  intro s c hs hc hs1 hs2
  have hfc := softExp_contDiff s
  have hf := softExp_deriv hs.ne'
  have hf1 := softExp_deriv2 s
  have e539 := hM539.2 s hs hs1 hs2
  have e542 := hM542.1 s hs hs1 hs2
  by_cases h1 : s < eightT1
  · simp only [h1, ↓reduceIte] at e539 ⊢
    filter_upwards [e539, e542, facts_A hM534 hM538] with δ h539 h542 hfa
    obtain ⟨hcfg, hfull, hM1, htype, hcol⟩ := hfa
    have hcap : capMin (softExp s) (codeQ + δ) (alongCurve (codeQ + δ) (curveV (codeQ + δ))) :=
      (h539 _ hcfg).mpr rfl
    exact finite_penalty hM501 hM507 hM509 hM512 hfc hf hf1 hM1 hc hcap hfull
      (fun X hX hcapX => (h539 X hX).mp hcapX) (h542 _ hcap) (Or.inr hcol) htype
  by_cases h2 : s < eightT2
  · simp only [h1, h2, ↓reduceIte] at e539 ⊢
    filter_upwards [e539, e542, facts_B hM534 hM538] with δ h539 h542 hfb
    obtain ⟨hcfg, hfull, hM1, htype, hrow⟩ := hfb
    have hcap : capMin (softExp s) (codeQ + δ) (alongCurve (codeQ + δ) 0) :=
      (h539 _ hcfg).mpr rfl
    exact finite_penalty hM501 hM507 hM509 hM512 hfc hf hf1 hM1 hc hcap hfull
      (fun X hX hcapX => (h539 X hX).mp hcapX) (h542 _ hcap) (Or.inl hrow) htype
  · simp only [h1, h2, ↓reduceIte] at e539 ⊢
    filter_upwards [e539, e542, facts_C hM501 hM534] with δ h539 h542 hfC
    obtain ⟨hcfg, hfull, hM1, htype, hrow⟩ := hfC
    have hsh := shape_inHalf_antiprism (codeQ + δ)
    have hcap : capMin (softExp s) (codeQ + δ) (inHalf (codeQ + δ) 0 0 0) :=
      (h539 _ hcfg).mpr hsh
    exact finite_penalty hM501 hM507 hM509 hM512 hfc hf hf1 hM1 hc hcap hfull
      (fun X hX hcapX => ((h539 X hX).mp hcapX).trans hsh.symm) (h542 _ hcap) (Or.inl hrow)
      htype

end Sphere.Work.M543
