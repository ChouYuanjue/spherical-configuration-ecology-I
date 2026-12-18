import SphereWork.M544.Mid

/-!
# M544：八点三指数手性半转的全局实现

由 M541，对小放宽量取严格正权 `w = mixW M`，混合原势 `mixSoft w` 的约束极小者在全等意义下
唯一地是约束曲线中点；M542 给出其正接触乘子与核上的正曲率。中点十二条活跃边满行秩，
由一般的有限罚项延拓（M501、M507、M509、M512）得到唯一非退化的全局最低全等类，类型与中点
相同，即 `C2 [2,2,2,2]`（M538）。带罚项的势写成三项正指数
`10 e^{t/10} + (w/20) e^{20t} + (c/H) e^{-HM} e^{Ht}` 加常数。
-/

noncomputable section
open scoped RealInnerProductSpace Topology
open Filter

namespace Sphere.Work.M544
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

theorem mix_deriv (w t : ℝ) :
    HasDerivAt (mixSoft w) (Real.exp (1 / 10 * t) + w * Real.exp (20 * t)) t := by
  show HasDerivAt (fun t => softExp (1 / 10) t + w * softExp 20 t) _ t
  exact (softExp_deriv (by norm_num) t).add ((softExp_deriv (by norm_num) t).const_mul w)

theorem mix_deriv2 (w t : ℝ) :
    HasDerivAt (fun t => Real.exp (1 / 10 * t) + w * Real.exp (20 * t))
      (1 / 10 * Real.exp (1 / 10 * t) + w * (20 * Real.exp (20 * t))) t :=
  (softExp_deriv2 (1 / 10) t).add ((softExp_deriv2 20 t).const_mul w)

theorem mix_contDiff (w : ℝ) : ContDiff ℝ 2 (mixSoft w) := by
  unfold mixSoft softExp
  fun_prop

/-- 带罚项的混合势是三项正指数加常数。 -/
theorem finiteSpectrum3 {w M c H : ℝ} (hw : 0 < w) (hc : 0 < c) (hH : 0 < H) :
    FiniteSpectrum (cappedPot (mixSoft w) M c H) 3 := by
  refine ⟨by norm_num, ![10, w / 20, c / H * Real.exp (-(H * M))], ![1 / 10, 20, H],
    -10 - w / 20, fun j => ?_, fun t _ => ?_⟩
  · fin_cases j
    · exact ⟨by norm_num, by norm_num⟩
    · exact ⟨by simp; positivity, by norm_num⟩
    · exact ⟨by simp; positivity, by simpa using hH⟩
  · simp only [cappedPot, mixSoft, softExp, expPot, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    rw [show H * (t - M) = -(H * M) + H * t by ring, Real.exp_add]
    field_simp
    ring

/-- 定理 M544。 -/
theorem m544 (hM501 : M501) (hM507 : M507) (hM509 : M509) (hM512 : M512) (hM534 : M534)
    (hM538 : M538) (hM541 : M541) (hM542 : M542) : M544 := by
  intro c hc
  filter_upwards [hM541.2, hM542.2, facts_mid hM534 hM538] with δ h541 h542 hF
  dsimp only at h541 h542
  obtain ⟨hw, -, hcap⟩ := h541
  obtain ⟨hcfg, hfull, hM1, htype, hrow⟩ := hF
  have hZcap := (hcap _ hcfg).mpr rfl
  have hgen := finite_penalty hM501 hM507 hM509 hM512 (mix_contDiff _) (mix_deriv _)
    (mix_deriv2 _) hM1 hc hZcap hfull (fun X hX h => (hcap X hX).mp h) h542 (Or.inl hrow) htype
  filter_upwards [hgen, eventually_gt_atTop 0] with H hX hH
  exact ⟨finiteSpectrum3 hw hc hH, hX⟩

end Sphere.Work.M544
