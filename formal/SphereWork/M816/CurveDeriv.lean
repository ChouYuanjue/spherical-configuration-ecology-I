import SphereWork.M816.Curve
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# M816：曲线的可微性与约束

曲线在 `t = 0` 可微，且在 `0` 附近保持构型、中心化、镜面与各点法向高度。
三个投影内积 `U₁ = ⟪P₂, P₃⟫`、`U₂ = ⟪P₁, P₃⟫`、`U₃ = ⟪P₁, P₂⟫` 在 `0` 附近满足
和为常数、平面 Gram 行列式为零，且 `U₃ = N/2 - r²`。
-/

noncomputable section
open scoped RealInnerProductSpace Topology

namespace Sphere.Work.M816
open Sphere Sphere.Tasks

/-! ## 标准排列的约束 -/

theorem preserves_of {Z : Points 7} {g : E → E} (π : Fin 7 → Fin 7) (hπ : ∀ i, π (π i) = i)
    (hg : ∀ i, g (Z i) = Z (π i)) : Preserves Z g := by
  ext x
  constructor
  · rintro ⟨y, ⟨i, rfl⟩, rfl⟩
    exact ⟨π i, (hg i).symm⟩
  · rintro ⟨i, rfl⟩
    exact ⟨Z (π i), ⟨π i, rfl⟩, by rw [hg, hπ]⟩

theorem refl_pm {q u : E} (huu : ⟪u, u⟫ = 1) (hq : ⟪q, u⟫ = 0) (a : ℝ) :
    reflection u (q + a • u) = q + (-a) • u := by
  have : ⟪q + a • u, u⟫ = a := by
    rw [inner_add_left, real_inner_smul_left, hq, huu]; ring
  rw [reflection, this]; module

theorem canon_mirror {e q1 q2 q3 u : E} {h : ℝ} (hu1 : ‖u‖ = 1) (huu : ⟪u, u⟫ = 1)
    (he : ⟪e, u⟫ = 0) (h1 : ⟪q1, u⟫ = 0) (h2 : ⟪q2, u⟫ = 0) (h3 : ⟪q3, u⟫ = 0) :
    Mirror (canon e q1 q2 q3 u h) u := by
  refine ⟨hu1, preserves_of ![0, 2, 1, 4, 3, 6, 5] (by decide) ?_⟩
  intro i
  fin_cases i
  · exact (refl_fix_iff u e huu).mpr he
  · exact refl_pm huu h1 h
  · show reflection u (q1 + (-h) • u) = q1 + h • u
    rw [refl_pm huu h1, neg_neg]
  · exact refl_pm huu h2 h
  · show reflection u (q2 + (-h) • u) = q2 + h • u
    rw [refl_pm huu h2, neg_neg]
  · exact refl_pm huu h3 h
  · show reflection u (q3 + (-h) • u) = q3 + h • u
    rw [refl_pm huu h3, neg_neg]

theorem canon_height {e q1 q2 q3 u : E} {h : ℝ} (huu : ⟪u, u⟫ = 1) (he : ⟪e, u⟫ = 0)
    (h1 : ⟪q1, u⟫ = 0) (h2 : ⟪q2, u⟫ = 0) (h3 : ⟪q3, u⟫ = 0) (i : Fin 7) :
    ⟪canon e q1 q2 q3 u h i, u⟫ = ![0, h, -h, h, -h, h, -h] i := by
  have hpm : ∀ q : E, ⟪q, u⟫ = 0 → ∀ a : ℝ, ⟪q + a • u, u⟫ = a := fun q hq a => by
    rw [inner_add_left, real_inner_smul_left, hq, huu]; ring
  fin_cases i
  · exact he
  · exact hpm q1 h1 h
  · exact hpm q1 h1 (-h)
  · exact hpm q2 h2 h
  · exact hpm q2 h2 (-h)
  · exact hpm q3 h3 h
  · exact hpm q3 h3 (-h)

theorem canon_centered {e q1 q2 q3 u : E} {h : ℝ}
    (hs : e + (2 : ℝ) • (q1 + q2 + q3) = 0) : Centered (canon e q1 q2 q3 u h) := by
  show ∑ i, canon e q1 q2 q3 u h i = 0
  rw [Fin.sum_univ_seven]
  simp only [canon, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [← hs]
  module

theorem norm_one_of_inner {x : E} (h : ⟪x, x⟫ = 1) : ‖x‖ = 1 := by
  rw [real_inner_self_eq_norm_sq] at h
  nlinarith [norm_nonneg x]

theorem canon_norm {e q1 q2 q3 u : E} {h : ℝ} (huu : ⟪u, u⟫ = 1) (hee : ⟪e, e⟫ = 1)
    (h1 : ⟪q1, u⟫ = 0) (h2 : ⟪q2, u⟫ = 0) (h3 : ⟪q3, u⟫ = 0) (n1 : ⟪q1, q1⟫ + h ^ 2 = 1)
    (n2 : ⟪q2, q2⟫ + h ^ 2 = 1) (n3 : ⟪q3, q3⟫ + h ^ 2 = 1) (i : Fin 7) :
    ‖canon e q1 q2 q3 u h i‖ = 1 := by
  apply norm_one_of_inner
  fin_cases i
  · exact hee
  · show ⟪q1 + h • u, q1 + h • u⟫ = 1
    rw [inner_pm huu h1 h1]; linarith
  · show ⟪q1 + (-h) • u, q1 + (-h) • u⟫ = 1
    rw [inner_pm huu h1 h1]; linarith
  · show ⟪q2 + h • u, q2 + h • u⟫ = 1
    rw [inner_pm huu h2 h2]; linarith
  · show ⟪q2 + (-h) • u, q2 + (-h) • u⟫ = 1
    rw [inner_pm huu h2 h2]; linarith
  · show ⟪q3 + h • u, q3 + h • u⟫ = 1
    rw [inner_pm huu h3 h3]; linarith
  · show ⟪q3 + (-h) • u, q3 + (-h) • u⟫ = 1
    rw [inner_pm huu h3 h3]; linarith

/-! ## 可微性 -/

section diff

variable {e p1 p2 p3 u : E} {r : ℝ}

theorem diff_P3t (t : ℝ) : DifferentiableAt ℝ (P3t u p3) t := by
  unfold P3t; fun_prop

theorem diff_Mt (t : ℝ) : DifferentiableAt ℝ (Mt e u p3) t := by
  unfold Mt P3t; fun_prop

theorem diff_JMt (t : ℝ) : DifferentiableAt ℝ (JMt e u p3) t := by
  unfold JMt; fun_prop

theorem Nt_fun (H : Hyp e p1 p2 p3 u r) : Nt e u p3 =
    fun t => 1 / 4 + r ^ 2 + Real.cos t * ⟪e, p3⟫ + Real.sin t * ⟪e, cross u p3⟫ :=
  funext (Nt_eq H)

theorem hasDerivAt_Nt (H : Hyp e p1 p2 p3 u r) :
    HasDerivAt (Nt e u p3) ⟪e, cross u p3⟫ 0 := by
  rw [Nt_fun H]
  have h1 := ((Real.hasDerivAt_cos 0).mul_const ⟪e, p3⟫).const_add (1 / 4 + r ^ 2)
  have h2 := (Real.hasDerivAt_sin 0).mul_const ⟪e, cross u p3⟫
  have h3 := h1.add h2
  simp only [Real.sin_zero, Real.cos_zero, neg_zero, zero_mul, one_mul, zero_add] at h3
  exact h3

theorem diff_Nt (t : ℝ) : DifferentiableAt ℝ (Nt e u p3) t := by
  unfold Nt
  exact (diff_Mt t).inner ℝ (diff_Mt t)

theorem diff_Rt (H : Hyp e p1 p2 p3 u r) : DifferentiableAt ℝ (Rt r e u p3) 0 := by
  unfold Rt
  exact ((differentiableAt_const _).sub ((diff_Nt 0).div_const 4)).div (diff_Nt 0)
    (Nt_zero_pos H).ne'

theorem diff_nut (H : Hyp e p1 p2 p3 u r) (lam : ℝ) :
    DifferentiableAt ℝ (nut lam r e u p3) 0 := by
  unfold nut
  refine (differentiableAt_const _).mul ((diff_Rt H).div_const _ |>.sqrt ?_)
  rw [div_self (Rt_zero_pos H).ne']
  exact one_ne_zero

theorem diff_P1t (H : Hyp e p1 p2 p3 u r) (lam : ℝ) :
    DifferentiableAt ℝ (P1t lam r e u p3) 0 := by
  unfold P1t
  exact ((diff_Mt 0).const_smul (1 / 2 : ℝ)).add ((diff_nut H lam).smul (diff_JMt 0))

theorem diff_P2t (H : Hyp e p1 p2 p3 u r) (lam : ℝ) :
    DifferentiableAt ℝ (P2t lam r e u p3) 0 := by
  unfold P2t
  exact ((diff_Mt 0).const_smul (1 / 2 : ℝ)).sub ((diff_nut H lam).smul (diff_JMt 0))

theorem diff_curve (H : Hyp e p1 p2 p3 u r) (h : ℝ) :
    DifferentiableAt ℝ (curve e p1 p2 p3 u r h) 0 := by
  have d1 := diff_P1t H (lamOf p1 p2 u)
  have d2 := diff_P2t H (lamOf p1 p2 u)
  have d3 := diff_P3t (u := u) (p3 := p3) 0
  refine differentiableAt_pi.mpr fun i => ?_
  fin_cases i
  · exact differentiableAt_const e
  · exact d1.add_const (h • u)
  · exact d1.add_const ((-h) • u)
  · exact d2.add_const (h • u)
  · exact d2.add_const ((-h) • u)
  · exact d3.add_const (h • u)
  · exact d3.add_const ((-h) • u)

/-! ## 在零附近成立的等式 -/

theorem ev_N (H : Hyp e p1 p2 p3 u r) : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < Nt e u p3 t :=
  (diff_Nt 0).continuousAt.eventually_mem (Ioi_mem_nhds (Nt_zero_pos H))

theorem ev_R (H : Hyp e p1 p2 p3 u r) : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < Rt r e u p3 t :=
  (diff_Rt H).continuousAt.eventually_mem (Ioi_mem_nhds (Rt_zero_pos H))

theorem ev_nu (H : Hyp e p1 p2 p3 u r) :
    ∀ᶠ t in 𝓝 (0 : ℝ), nut (lamOf p1 p2 u) r e u p3 t ^ 2 = Rt r e u p3 t := by
  filter_upwards [ev_R H] with t ht
  have h0 := Rt_zero_pos H
  unfold nut
  rw [mul_pow, Real.sq_sqrt (div_nonneg ht.le h0.le), lam_sq H]
  field_simp

/-- 在零附近：三个投影长度为 `r`，前两个的内积为 `N/2 - r²`。 -/
theorem ev_inner (H : Hyp e p1 p2 p3 u r) : ∀ᶠ t in 𝓝 (0 : ℝ),
    ⟪P1t (lamOf p1 p2 u) r e u p3 t, P1t (lamOf p1 p2 u) r e u p3 t⟫ = r ^ 2 ∧
      ⟪P2t (lamOf p1 p2 u) r e u p3 t, P2t (lamOf p1 p2 u) r e u p3 t⟫ = r ^ 2 ∧
      ⟪P1t (lamOf p1 p2 u) r e u p3 t, P2t (lamOf p1 p2 u) r e u p3 t⟫ =
        Nt e u p3 t / 2 - r ^ 2 := by
  filter_upwards [ev_N H, ev_nu H] with t hN hnu
  exact P12t_inner H hN.ne' hnu

end diff

/-! ## 曲线保持约束 -/

theorem curve_stat {e p1 p2 p3 u : E} {r h : ℝ} (H : Hyp e p1 p2 p3 u r) (hu1 : ‖u‖ = 1)
    (hrh : r ^ 2 + h ^ 2 = 1) (hY : Configuration (canon e p1 p2 p3 u h)) {f : ℝ → ℝ}
    (hS : Stat f (canon e p1 p2 p3 u h) u) :
    HasDerivAt (fun t => Energy (dot f) (curve e p1 p2 p3 u r h t)) 0 0 := by
  have hd := diff_curve H h
  have hc := hd.continuousAt
  have h0 := curve_zero H h
  -- 下标互异在零附近保持
  have hinj : ∀ i j : Fin 7, ∀ᶠ t in 𝓝 (0 : ℝ),
      i ≠ j → curve e p1 p2 p3 u r h t i ≠ curve e p1 p2 p3 u r h t j := by
    intro i j
    by_cases hij : i = j
    · exact Filter.Eventually.of_forall fun _ h => absurd hij h
    · have hci := (continuousAt_pi.mp hc) i
      have hcj := (continuousAt_pi.mp hc) j
      have hne : curve e p1 p2 p3 u r h 0 i - curve e p1 p2 p3 u r h 0 j ≠ 0 := by
        rw [h0, sub_ne_zero]; exact fun hyp => hij (hY.1 hyp)
      filter_upwards [(hci.sub hcj).eventually_ne hne] with t ht _
      exact fun hyp => ht (by simp only [Pi.sub_apply, hyp, sub_self])
  have hinj' : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i j : Fin 7,
      i ≠ j → curve e p1 p2 p3 u r h t i ≠ curve e p1 p2 p3 u r h t j :=
    Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j => hinj i j
  apply hS _ h0 hd
  filter_upwards [hinj', ev_inner H] with t ht hin
  obtain ⟨n1, n2, -⟩ := hin
  have hu := P12t_u H (lamOf p1 p2 u) t
  have hs : e + (2 : ℝ) • (P1t (lamOf p1 p2 u) r e u p3 t + P2t (lamOf p1 p2 u) r e u p3 t +
      P3t u p3 t) = 0 := by
    rw [Psum]; module
  refine ⟨⟨fun i j hij => ?_, canon_norm H.huu H.hee hu.1 hu.2 (P3t_u H t) (by linarith)
    (by linarith) (by rw [P3t_norm H t]; linarith)⟩, canon_centered hs,
    canon_mirror hu1 H.huu H.heu hu.1 hu.2 (P3t_u H t), fun i => ?_⟩
  · by_contra hne
    exact ht i j hne hij
  · show ⟪canon _ _ _ _ u h i, u⟫ = ⟪canon e p1 p2 p3 u h i, u⟫
    rw [canon_height H.huu H.heu hu.1 hu.2 (P3t_u H t),
      canon_height H.huu H.heu H.h1u H.h2u H.h3u]

end Sphere.Work.M816
