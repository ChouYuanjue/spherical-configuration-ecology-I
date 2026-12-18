import SphereWork.M539.CasePos

/-!
# M539：曲线能量的端点选择

`E(M, v) = F(cpt M v)` 在 `(q, 0)` 附近二阶连续可微。`v = 0` 时 `b = e`，两条近端边给出
`cos θ = sin θ`，即 `ψ = 0`；由反射对称，`∂ᵥE(M, 0) = 0`。`∂ᵥ²E(q, 0) = 2·curveCoef 2 s`，
由连续性在附近保持符号，故 `E(M, ·)` 在 `[0, curveV M]` 上严格单调。
-/

noncomputable section
open Filter Topology

namespace Sphere.Work.M539
open Sphere Sphere.Tasks

/-- 曲线能量。 -/
def EE (f : ℝ → ℝ) (p : ℝ × ℝ) : ℝ := F f (cpt p.1 p.2)

def e2 : ℝ × ℝ := (0, 1)

theorem EE_line (f : ℝ → ℝ) (M t : ℝ) : EE f ((M, 0) + t • e2) = F f (cpt M t) := by
  simp [EE, e2]

/-- 曲线能量的光滑球。 -/
theorem EE_ball {f : ℝ → ℝ} (hf : ∀ t < 1, ContDiffAt ℝ 2 f t) :
    ∃ r > 0, ContDiffOn ℝ 2 (EE f) (Metric.ball (codeQ, 0) r) ∧
      ∀ p ∈ Metric.ball (codeQ, 0) r, CDom p ∧
        Good (hA (cpt p.1 p.2)) (hB (cpt p.1 p.2)) (hH (cpt p.1 p.2)) (hE (cpt p.1 p.2))
          (hC (cpt p.1 p.2)) (hS (cpt p.1 p.2)) ∧ dist (cpt p.1 p.2) base < (0 : ℝ) + 1 ∧
        ContDiffAt ℝ 2 (F f) (cpt p.1 p.2) := by
  obtain ⟨ε, hε, hgood, hsm⟩ := F_ball hf
  have hev : ∀ᶠ p : ℝ × ℝ in 𝓝 (codeQ, 0), CDom p ∧ dist (cpt p.1 p.2) base < min ε 1 :=
    cdom_near.and (cpt_tendsto.eventually (Metric.ball_mem_nhds _ (lt_min hε one_pos)))
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hev
  have hpt : ∀ p ∈ Metric.ball (codeQ, 0) r, CDom p ∧
      Good (hA (cpt p.1 p.2)) (hB (cpt p.1 p.2)) (hH (cpt p.1 p.2)) (hE (cpt p.1 p.2))
        (hC (cpt p.1 p.2)) (hS (cpt p.1 p.2)) ∧ dist (cpt p.1 p.2) base < (0 : ℝ) + 1 ∧
      ContDiffAt ℝ 2 (F f) (cpt p.1 p.2) := by
    intro p hp
    obtain ⟨h1, h2⟩ := hball hp
    have h3 : dist (cpt p.1 p.2) base < ε := lt_of_lt_of_le h2 (min_le_left _ _)
    refine ⟨h1, hgood _ h3, by linarith [min_le_right ε 1], ?_⟩
    exact hsm.contDiffAt (Metric.isOpen_ball.mem_nhds h3)
  refine ⟨r, hr, fun p hp => ?_, hpt⟩
  obtain ⟨h1, -, -, h4⟩ := hpt p hp
  exact (h4.comp p (cd_cpt h1)).contDiffWithinAt

/-! ## `v = 0` 处 -/

theorem psi_zero {M : ℝ} (hD : CDom (M, 0))
    (hG : Good (hA (cpt M 0)) (hB (cpt M 0)) (hH (cpt M 0)) (hE (cpt M 0)) (hC (cpt M 0))
      (hS (cpt M 0))) : curvePsi M 0 = 0 := by
  obtain ⟨hM, hr, hd, -, -, hz1, hz2⟩ := hD
  obtain ⟨c1, c2⟩ := curve_contacts hG hM hr hd
  have hbe : hB (cpt M 0) = hE (cpt M 0) := by simp [hB, hE, cpt]
  rw [hbe] at c2
  have hcs : hC (cpt M 0) = hS (cpt M 0) := by
    unfold Qp at c1 c2
    have hR := mul_pos hG.Rh hG.Re
    have : R (hH (cpt M 0)) * R (hE (cpt M 0)) * (hC (cpt M 0) - hS (cpt M 0)) = 0 := by
      linarith
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hR.ne'
    · linarith
  rw [hC_cpt, hS_cpt, Real.cos_arccos hz1.le hz2.le, Real.sin_arccos] at hcs
  have hz0 : 0 ≤ zz M 0 := by rw [hcs]; exact Real.sqrt_nonneg _
  have hsq : zz M 0 ^ 2 = 1 - zz M 0 ^ 2 := by
    have := congrArg (· ^ 2) hcs
    simp only at this
    rw [Real.sq_sqrt (by nlinarith)] at this
    exact this
  have hzv : zz M 0 = Real.sqrt 2 / 2 := by
    have h2 : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by rw [div_pow, sqrt2_sq]; norm_num
    have hp : 0 ≤ Real.sqrt 2 / 2 := by positivity
    nlinarith [sq_nonneg (zz M 0 - Real.sqrt 2 / 2), sq_nonneg (zz M 0 + Real.sqrt 2 / 2)]
  rw [curvePsi_eq, cpsi, ← zz, hzv, ← cos_pi4, Real.arccos_cos (by positivity)
    (by linarith [Real.pi_pos])]
  ring

/-- `∂ᵥE(M, 0) = 0`。 -/
theorem EE_D1_zero {f : ℝ → ℝ} {r : ℝ} (hsm : ContDiffOn ℝ 2 (EE f) (Metric.ball (codeQ, 0) r))
    (hpt : ∀ p ∈ Metric.ball (codeQ, 0) r, CDom p ∧
      Good (hA (cpt p.1 p.2)) (hB (cpt p.1 p.2)) (hH (cpt p.1 p.2)) (hE (cpt p.1 p.2))
        (hC (cpt p.1 p.2)) (hS (cpt p.1 p.2)) ∧ dist (cpt p.1 p.2) base < (0 : ℝ) + 1 ∧
      ContDiffAt ℝ 2 (F f) (cpt p.1 p.2))
    {M : ℝ} (hp : ((M, 0) : ℝ × ℝ) ∈ Metric.ball (codeQ, 0) r) :
    fderiv ℝ (EE f) (M, 0) e2 = 0 := by
  obtain ⟨hD, hG, -, hF⟩ := hpt _ hp
  have h1 := line_hasDerivAt hsm Metric.isOpen_ball (p := ((M, 0) : ℝ × ℝ)) (w := e2) (t := 0)
    (by simpa using hp)
  simp only [zero_smul, add_zero] at h1
  have hc := curve_hasDerivAt_v hD
  have hFd := (hF.differentiableAt (by norm_num)).hasFDerivAt
  have h2 := hFd.comp_hasDerivAt (0 : ℝ) hc
  have hfun : (fun t : ℝ => EE f ((M, 0) + t • e2)) = (F f ∘ fun v => cpt M v) := by
    funext t; exact EE_line f M t
  rw [hfun] at h1
  have heq := h1.unique h2
  rw [heq]
  have hψ := psi_zero hD hG
  have hpt0 : cpt M 0 = (M, curveU M 0, 0, 0) := by simp [cpt, hψ]
  simp only at hpt0 ⊢
  rw [hpt0]
  rw [hpt0] at hFd
  exact DF_v_zero (hFd.differentiableAt)

/-- `∂ᵥ²E(q, 0) = 2·curveCoef 2 s`。 -/
theorem EE_D2_base {f : ℝ → ℝ} {r : ℝ} (hr : 0 < r)
    (hsm : ContDiffOn ℝ 2 (EE f) (Metric.ball (codeQ, 0) r)) :
    fderiv ℝ (fderiv ℝ (EE f)) (codeQ, 0) e2 e2 = iteratedDeriv 2 (curveEnergy f codeQ) 0 := by
  have hfun : (fun t : ℝ => EE f (((codeQ, 0) : ℝ × ℝ) + t • e2)) = curveEnergy f codeQ := by
    funext t
    rw [EE_line]
    simp only [F, cpt, curveEnergy, alongCurve]
  rw [← iter2_line hsm Metric.isOpen_ball (Metric.mem_ball_self hr), hfun]

end Sphere.Work.M539
