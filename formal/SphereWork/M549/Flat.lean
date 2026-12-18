/- Adapted from SphereWork/M537/Flat.lean by @Fenyutanchan,
   Phat-137/spherical-configuration-ecology-I #826, CC BY-NC 4.0.
   Source tree 49a0b18657115d659975d253bac5a0cf8c05683c.
   M549 uses local names and imports. -/
import SphereWork.M549.D2
import SphereWork.M549.Equal

/-!
# M537：`inHalf` 能量在对称点的平坦方向

`F f p` 在编码点的一个球内二阶连续可微。由三个全等对称，`DF` 在 `(M, 0, 0, 0)` 处沿
`u, v, ψ` 三个方向为零。本文件取自@Fenyutanchan 在 PR #821（M539）中的 `Part1.lean`。
-/

noncomputable section
open Filter Topology

namespace Sphere.Proofs.M549Work
open Sphere Sphere.Tasks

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

/-! ## 一般引理 -/

section general
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {G : V → ℝ} {U : Set V}

theorem deriv_differentiableAt {γ : ℝ → V} (hγ : ContDiffAt ℝ 2 γ 0) :
    DifferentiableAt ℝ (deriv γ) 0 := by
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ γ) 0 := hγ.fderiv_right (by norm_num)
  have h2 : ContDiffAt ℝ 1 (fun t => fderiv ℝ γ t 1) 0 := h1.clm_apply contDiffAt_const
  exact h2.differentiableAt (by norm_num)

/-- 偶函数在零处的方向导数为零。 -/
theorem fderiv_even_zero {p w : V} (hd : DifferentiableAt ℝ G p)
    (heven : ∀ t : ℝ, G (p + (-t) • w) = G (p + t • w)) : fderiv ℝ G p w = 0 := by
  have h1 : HasDerivAt (fun t : ℝ => G (p + t • w)) (fderiv ℝ G (p + (0 : ℝ) • w) w) 0 := by
    have hl := line_deriv p w (0 : ℝ)
    have hd' : DifferentiableAt ℝ G (p + (0 : ℝ) • w) := by simpa using hd
    exact hd'.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hl
  have h1' : HasDerivAt (fun t : ℝ => G (p + t • w)) (fderiv ℝ G (p + (0 : ℝ) • w) w)
      (-0 : ℝ) := by rw [neg_zero]; exact h1
  have h2 := h1'.comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
  have heq : ((fun t : ℝ => G (p + t • w)) ∘ Neg.neg) = fun t : ℝ => G (p + t • w) := by
    funext t; simp only [Function.comp]; exact heven t
  rw [heq] at h2
  have := h1.unique h2
  simp only [zero_smul, add_zero] at this
  linarith

end general

/-! ## 编码点的一阶与二阶量 -/

def wψ : P4 := (0, 0, 0, 1)

theorem F_line (f : ℝ → ℝ) (p w : P4) (t : ℝ) :
    F f (p + t • w) = F f (p.1 + t * w.1, p.2.1 + t * w.2.1, p.2.2.1 + t * w.2.2.1,
      p.2.2.2 + t * w.2.2.2) := by
  obtain ⟨a, b, c, d⟩ := p; obtain ⟨w1, w2, w3, w4⟩ := w
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]

/-- 在 `v = ψ = 0` 的点，`DF` 沿 `(0, 0, 1, z)` 为零（由反射对称）。 -/
theorem DF_v_zero {f : ℝ → ℝ} {M a z : ℝ} (hd : DifferentiableAt ℝ (F f) (M, a, 0, 0)) :
    fderiv ℝ (F f) (M, a, 0, 0) (0, 0, 1, z) = 0 := by
  apply fderiv_even_zero hd
  intro t
  rw [F_line, F_line]
  simp only [mul_zero, add_zero, mul_one, zero_add]
  have := shape_refl M a t (t * z)
  rw [show -(t * z) = -t * z by ring] at this
  exact energy_shape f this

/-- 在 `u = v = ψ = 0` 的点，`DF` 沿 `(0, x, y, 0)` 为零。 -/
theorem DF_uv_zero {f : ℝ → ℝ} {M x y : ℝ} (hd : DifferentiableAt ℝ (F f) (M, 0, 0, 0)) :
    fderiv ℝ (F f) (M, 0, 0, 0) (0, x, y, 0) = 0 := by
  apply fderiv_even_zero hd
  intro t
  rw [F_line, F_line]
  simp only [mul_zero, add_zero, zero_add]
  have := shape_neg M (t * x) (t * y) 0
  rw [show -(t * x) = -t * x by ring, show -(t * y) = -t * y by ring] at this
  exact energy_shape f this

theorem DF_psi_zero {f : ℝ → ℝ} {M : ℝ} (hd : DifferentiableAt ℝ (F f) (M, 0, 0, 0)) :
    fderiv ℝ (F f) (M, 0, 0, 0) wψ = 0 := by
  apply fderiv_even_zero hd
  intro t
  rw [F_line, F_line]
  simp only [wψ, mul_zero, add_zero, mul_one, zero_add]
  have := shape_refl M 0 0 t
  rw [neg_zero] at this
  exact energy_shape f this

/-- `DF` 在 `(M, 0, 0, 0)` 处只依赖 `M` 分量。 -/
theorem DF_slice_zero {f : ℝ → ℝ} {M : ℝ} (hd : DifferentiableAt ℝ (F f) (M, 0, 0, 0))
    (w : P4) (hw : w.1 = 0) : fderiv ℝ (F f) (M, 0, 0, 0) w = 0 := by
  obtain ⟨w1, w2, w3, w4⟩ := w
  simp only at hw
  subst hw
  have hdec : ((0 : ℝ), w2, w3, w4) = ((0 : ℝ), w2, w3, (0 : ℝ)) + w4 • wψ := by
    simp [wψ]
  rw [hdec, map_add, map_smul, DF_uv_zero hd, DF_psi_zero hd, smul_zero, add_zero]

end Sphere.Proofs.M549Work
