import SphereWork.M541.B.D2
import SphereWork.M541.B.CurvePts

/-!
# M541（B）：两条近端等式确定曲线参数

若 `inHalf M u v ψ` 的两条近端边都取 `M`，则 `cos θ = (M + he)/(R(h)R(e))`、
`sin θ = (M + hb)/(R(h)R(b))`；两式平方相加并利用 `be = M` 得二次式，取正根即
`h = curveD M v`，从而 `u = curveU M v`、`ψ = curvePsi M v`。
另给出谱函数的光滑性与移动时近端边的单调性。
本文件复制自本人已合并的 `SphereWork/M538/` 同名文件（PR #820）。
-/

noncomputable section
open Filter Topology

namespace Sphere.Work.M541.B
open Sphere Sphere.Tasks

/-! ## 有限谱的光滑性 -/

theorem smooth_of_spec {k : ℕ} {f : ℝ → ℝ} (hf : FiniteSpectrum f k) :
    ∀ t < 1, ContDiffAt ℝ 2 f t := by
  obtain ⟨-, w, lam, c, -, hrep⟩ := hf
  intro t ht
  have hg : ContDiff ℝ 2 (fun t => c + ∑ j, w j * expPot (lam j) t) := by
    unfold expPot; fun_prop
  apply hg.contDiffAt.congr_of_eventuallyEq
  filter_upwards [Iio_mem_nhds ht] with s hs
  exact hrep s hs

/-! ## 能量的光滑球 -/

theorem F_ball {f : ℝ → ℝ} (hf : ∀ t < 1, ContDiffAt ℝ 2 f t) :
    ∃ ε > 0, (∀ p, dist p base < ε → Good (hA p) (hB p) (hH p) (hE p) (hC p) (hS p)) ∧
      ContDiffOn ℝ 2 (F f) (Metric.ball base ε) := by
  obtain ⟨ε, hε, hgood⟩ := good_ball
  refine ⟨ε, hε, hgood, fun p hp => ?_⟩
  have hG := hgood p hp
  have h1 : ContDiffAt ℝ 2 (Fc f) p := cd_Fc hf hG
  have h2 : F f =ᶠ[𝓝 p] Fc f := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hp] with q hq
    exact F_eq_Fc f (hgood q hq)
  exact (h1.congr_of_eventuallyEq h2).contDiffWithinAt

/-! ## 移动时近端边的单调性 -/

/-- `i` 缩小、`j` 放大同一倍数时，跨环正号项不增。 -/
theorem Qp_shift {i j s l : ℝ} (hi : 0 < i) (hj : 0 < j) (hl : 1 ≤ l) (hij : i ≤ j)
    (hi1 : i ^ 2 ≤ 1) (hj1 : (j * l) ^ 2 ≤ 1) (hs : 0 ≤ s) :
    Qp (i / l) (j * l) s ≤ Qp i j s := by
  have hl0 : 0 < l := by linarith
  have hprod : i / l * (j * l) = i * j := by field_simp
  have hi' : (i / l) ^ 2 ≤ 1 := by
    rw [div_pow]
    calc i ^ 2 / l ^ 2 ≤ i ^ 2 := div_le_self (by positivity) (by nlinarith)
      _ ≤ 1 := hi1
  have hj0 : j ^ 2 ≤ 1 := by
    have hl2 : 1 ≤ l ^ 2 := by nlinarith
    have : j ^ 2 * 1 ≤ j ^ 2 * l ^ 2 := mul_le_mul_of_nonneg_left hl2 (sq_nonneg j)
    rw [mul_pow] at hj1
    linarith
  have hRR : R (i / l) * R (j * l) ≤ R i * R j := by
    rw [R_mul_R hi', R_mul_R hi1]
    apply Real.sqrt_le_sqrt
    have key : (1 - i ^ 2) * (1 - j ^ 2) - (1 - (i / l) ^ 2) * (1 - (j * l) ^ 2) =
        (l ^ 2 - 1) * (j ^ 2 - i ^ 2 / l ^ 2) := by
      field_simp
      ring
    have h1 : 0 ≤ l ^ 2 - 1 := by nlinarith
    have h2 : 0 ≤ j ^ 2 - i ^ 2 / l ^ 2 := by
      have : i ^ 2 / l ^ 2 ≤ i ^ 2 := div_le_self (by positivity) (by nlinarith)
      nlinarith
    nlinarith [mul_nonneg h1 h2]
  unfold Qp
  rw [hprod]
  nlinarith [mul_le_mul_of_nonneg_right hRR hs]

/-! ## 解出曲线参数 -/

/-- 二次式的解。 -/
theorem quad_solve {M h b e k : ℝ} (hM : 0 < M) (hM1 : M < 1) (hbe : b * e = M)
    (hk : k * (1 + M) = M * (b + e))
    (hLR : (M + h * e) ^ 2 * (1 - b ^ 2) + (M + h * b) ^ 2 * (1 - e ^ 2) =
      (1 - h ^ 2) * (1 - b ^ 2) * (1 - e ^ 2)) :
    h ^ 2 + 2 * k * h + b ^ 2 + e ^ 2 - 1 = 0 := by
  have hquad0 : (1 - M ^ 2) * (h ^ 2 + 2 * k * h + b ^ 2 + e ^ 2 - 1) = 0 := by
    linear_combination hLR -
      (-(h ^ 2 + 1) * (b * e + M) - 2 * M * b * h - 2 * M * e * h) * hbe -
      (-2 * h * (1 - M)) * hk
  have hpos : 0 < 1 - M ^ 2 := by nlinarith
  rcases mul_eq_zero.mp hquad0 with h0 | h0
  · exact absurd h0 hpos.ne'
  · exact h0

/-- 两式平方相加。 -/
theorem sq_add_eq {M h b e c s : ℝ} (rh : R h ^ 2 = 1 - h ^ 2) (rb : R b ^ 2 = 1 - b ^ 2)
    (re : R e ^ 2 = 1 - e ^ 2) (hcs : c ^ 2 + s ^ 2 = 1)
    (ec : R h * R e * c = M + h * e) (es : R h * R b * s = M + h * b) :
    (M + h * e) ^ 2 * (1 - b ^ 2) + (M + h * b) ^ 2 * (1 - e ^ 2) =
      (1 - h ^ 2) * (1 - b ^ 2) * (1 - e ^ 2) := by
  have ec2 : (1 - h ^ 2) * (1 - e ^ 2) * c ^ 2 = (M + h * e) ^ 2 := by
    rw [← ec, ← rh, ← re]; ring
  have es2 : (1 - h ^ 2) * (1 - b ^ 2) * s ^ 2 = (M + h * b) ^ 2 := by
    rw [← es, ← rh, ← rb]; ring
  rw [← ec2, ← es2]
  linear_combination ((1 - h ^ 2) * (1 - b ^ 2) * (1 - e ^ 2)) * hcs

theorem solve_curve {M u v ψ : ℝ}
    (hG : Good (hA (M, u, v, ψ)) (hB (M, u, v, ψ)) (hH (M, u, v, ψ)) (hE (M, u, v, ψ))
      (hC (M, u, v, ψ)) (hS (M, u, v, ψ))) (hψ : |ψ| < 1 / 2)
    (c1 : Qp (hH (M, u, v, ψ)) (hE (M, u, v, ψ)) (hC (M, u, v, ψ)) = M)
    (c2 : Qp (hH (M, u, v, ψ)) (hB (M, u, v, ψ)) (hS (M, u, v, ψ)) = M) :
    u = curveU M v ∧ ψ = curvePsi M v := by
  have hM : 0 < M := hG.p1_pos
  have hM1 : M < 1 := by
    have := hG.M_lt (hAH (M, u, v, ψ) hM.le); linarith
  have hbe : cb M v * ce M v = M := cb_ce hM.le v
  have hk : ck M v * (1 + M) = M * (cb M v + ce M v) := by
    have : (1 + M) ≠ 0 := by positivity
    rw [ck]; field_simp
  have hEe : hE (M, u, v, ψ) = ce M v := rfl
  have hBb : hB (M, u, v, ψ) = cb M v := rfl
  have ec : R (hH (M, u, v, ψ)) * R (ce M v) * hC (M, u, v, ψ) =
      M + hH (M, u, v, ψ) * ce M v := by
    unfold Qp at c1; rw [hEe] at c1; linarith
  have es : R (hH (M, u, v, ψ)) * R (cb M v) * hS (M, u, v, ψ) =
      M + hH (M, u, v, ψ) * cb M v := by
    unfold Qp at c2; rw [hBb] at c2; linarith
  have hsb : cb M v ^ 2 ≤ 1 := hG.sb
  have hse : ce M v ^ 2 ≤ 1 := hG.se
  have hLR := sq_add_eq (R_sq hG.sh) (R_sq hsb) (R_sq hse) hG.cs ec es
  have hquad := quad_solve hM hM1 hbe hk hLR
  have hk0 : 0 ≤ ck M v := by
    rw [ck]; unfold cb ce; positivity
  have ph : 0 < hH (M, u, v, ψ) := hG.ph
  have hcr : cr M v = (hH (M, u, v, ψ) + ck M v) ^ 2 := by
    rw [cr]; linear_combination (-1 : ℝ) * hquad
  have hcd : cd M v = hH (M, u, v, ψ) := by
    rw [cd, hcr, Real.sqrt_sq (by linarith)]; ring
  have hU : u = curveU M v := by
    rw [curveU_eq, hcd]
    simp only [hH]
    rw [Real.exp_neg, div_mul_eq_div_div, div_self (Real.sqrt_pos.mpr hM).ne', one_div,
      inv_inv, Real.log_exp]
  refine ⟨hU, ?_⟩
  have hRR : R (hH (M, u, v, ψ)) * R (ce M v) ≠ 0 := (mul_pos hG.Rh hG.Re).ne'
  have hz : zz M v = hC (M, u, v, ψ) := by
    rw [zz, hcd, ← ec]
    exact mul_div_cancel_left₀ _ hRR
  have hθ : Real.arccos (hC (M, u, v, ψ)) = Real.pi / 4 + ψ := by
    simp only [hC]
    have hψ1 := abs_lt.mp hψ
    have hpi := Real.two_le_pi
    exact Real.arccos_cos (by linarith) (by linarith)
  rw [curvePsi_eq, cpsi, ← zz, hz, hθ]
  ring

end Sphere.Work.M541.B
