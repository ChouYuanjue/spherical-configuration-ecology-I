/- Adapted from SphereWork/M537/Half.lean by @Fenyutanchan,
   Phat-137/spherical-configuration-ecology-I #826, CC BY-NC 4.0.
   Source tree 49a0b18657115d659975d253bac5a0cf8c05683c.
   M549 uses local names and imports. -/
import SphereWork.M549.Tilted

/-!
# M537：倾斜角为零

若倾斜角 `φ > 0`，中点 `Y = inHalf M u v ψ` 的能量比 `P` 低 `m φ²/2`，跨环边至多超出
`φ²/2`。沿参数线段向中心回退 `s = φ²/((2 + √2/2) δ)`：中心处跨环边有 `(2 + √2/2) δ` 的
余量，二阶项至多 `K‖w‖² s`，故回退后可行；能量至多增加 `K‖w‖² s < m φ²/2`，
与 `P` 的极小性矛盾。于是 `φ = 0`，`P` 本身就是 `inHalf M u v ψ`。
-/

noncomputable section
open scoped RealInnerProductSpace
open Filter Topology

namespace Sphere.Proofs.M549Work
open Sphere Sphere.Tasks

/-- 跨环边是 `inHalf` 的四条相邻内积。 -/
theorem C_of_good {p : P4} (hG : Good (hA p) (hB p) (hH p) (hE p) (hC p) (hS p)) :
    Cab p = ⟪inHalf p.1 p.2.1 p.2.2.1 p.2.2.2 0, inHalf p.1 p.2.1 p.2.2.1 p.2.2.2 1⟫ ∧
    Chb p = ⟪inHalf p.1 p.2.1 p.2.2.1 p.2.2.2 1, inHalf p.1 p.2.1 p.2.2.1 p.2.2.2 2⟫ ∧
    Che p = ⟪inHalf p.1 p.2.1 p.2.2.1 p.2.2.2 2, inHalf p.1 p.2.1 p.2.2.1 p.2.2.2 3⟫ ∧
    Cae p = ⟪inHalf p.1 p.2.1 p.2.2.1 p.2.2.2 3, inHalf p.1 p.2.1 p.2.2.1 p.2.2.2 4⟫ := by
  rw [inHalf_hgt p, hG.ip, hG.ip, hG.ip, hG.ip]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-! ## 回退的矛盾 -/

section notilt
variable {f : ℝ → ℝ} {ε K m M δ φ : ℝ} {p : P4} {P : Points 8}

theorem no_tilt (hε : 0 < ε)
    (hgood : ∀ x, dist x base < ε → Good (hA x) (hB x) (hH x) (hE x) (hC x) (hS x))
    (hF : ContDiffOn ℝ 2 (F f) (Metric.ball base ε))
    (hC1 : ContDiffOn ℝ 2 Cab (Metric.ball base ε))
    (hC2 : ContDiffOn ℝ 2 Cae (Metric.ball base ε))
    (hC3 : ContDiffOn ℝ 2 Chb (Metric.ball base ε))
    (hC4 : ContDiffOn ℝ 2 Che (Metric.ball base ε)) (hK0 : 0 ≤ K)
    (hKF : ∀ y ∈ Metric.closedBall base (ε / 2), ‖fderiv ℝ (fderiv ℝ (F f)) y‖ ≤ K)
    (hK1 : ∀ y ∈ Metric.closedBall base (ε / 2), ‖fderiv ℝ (fderiv ℝ Cab) y‖ ≤ K)
    (hK2 : ∀ y ∈ Metric.closedBall base (ε / 2), ‖fderiv ℝ (fderiv ℝ Cae) y‖ ≤ K)
    (hK3 : ∀ y ∈ Metric.closedBall base (ε / 2), ‖fderiv ℝ (fderiv ℝ Chb) y‖ ≤ K)
    (hK4 : ∀ y ∈ Metric.closedBall base (ε / 2), ‖fderiv ℝ (fderiv ℝ Che) y‖ ≤ K)
    (hδ : 0 < δ) (hM : M = codeQ + δ) (hp1 : p.1 = M)
    (hp : p ∈ Metric.closedBall base (ε / 2)) (hcap : capMin f M P) (hφ : 0 ≤ φ)
    (hEn : F f p ≤ Energy (dot f) P - m * φ ^ 2 / 2)
    (e1 : Cab p ≤ M + φ ^ 2 / 2) (e2 : Cae p ≤ M + φ ^ 2 / 2)
    (e3 : Chb p ≤ M + φ ^ 2 / 2) (e4 : Che p ≤ M + φ ^ 2 / 2)
    (hs1 : φ ^ 2 ≤ (2 + Real.sqrt 2 / 2) * δ)
    (hw1 : K * ‖dirW p‖ ^ 2 ≤ (2 + Real.sqrt 2 / 2) * δ / 2)
    (hw2 : K * ‖dirW p‖ ^ 2 < m * ((2 + Real.sqrt 2 / 2) * δ) / 2) : φ = 0 := by
  by_contra hne
  have hφp : 0 < φ := lt_of_le_of_ne hφ (Ne.symm hne)
  set A := 2 + Real.sqrt 2 / 2 with hAdef
  have hA0 : 0 < A := by positivity
  have hAδ : 0 < A * δ := mul_pos hA0 hδ
  set s := φ ^ 2 / (A * δ) with hsdef
  have hs0 : 0 < s := by positivity
  have hs1' : s ≤ 1 := by rw [hsdef, div_le_one hAδ]; exact hs1
  have hsA : s * (A * δ) = φ ^ 2 := by rw [hsdef]; field_simp
  have hsI : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs0.le, hs1'⟩
  set p' : P4 := (p.1, (1 - s) * p.2.1, (1 - s) * p.2.2.1, (1 - s) * p.2.2.2) with hp'
  have hp'mem : p' ∈ Metric.closedBall base (ε / 2) := by
    have := seg_mem hp (t := 1 - s) ⟨by linarith, by linarith⟩
    rwa [cen_add] at this
  have hG' := hgood p' (lt_of_le_of_lt (Metric.mem_closedBall.mp hp'mem) (by linarith))
  have hM0 : 0 ≤ M := by have := q_pos; linarith
  have hp'1 : p'.1 = M := hp1
  have hah : hA p' * hH p' = M := by rw [hAH p' (by rw [hp'1]; exact hM0), hp'1]
  have hbe : hB p' * hE p' = M := by rw [hBE p' (by rw [hp'1]; exact hM0), hp'1]
  have hM1 : M ≤ 1 := by have := hG'.M_lt hah; linarith
  have hcen : cen p = (M, 0, 0, 0) := by simp [cen, hp1]
  obtain ⟨c1, c2, c3, c4⟩ := C_cen hM0 hM1
  have hMq : M - codeQ = δ := by rw [hM]; ring
  have hw0 : 0 ≤ K * ‖dirW p‖ ^ 2 := by positivity
  -- 回退后的四条跨环边
  have key : ∀ x y : ℝ, x = M - A * (M - codeQ) → y ≤ M + φ ^ 2 / 2 →
      s * x + (1 - s) * y + K * ‖dirW p‖ ^ 2 * s ≤ M := by
    intro x y hx hy
    rw [hx, hMq]
    have t1 : (1 - s) * (y - M) ≤ (1 - s) * (φ ^ 2 / 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have t2 : K * ‖dirW p‖ ^ 2 * s ≤ A * δ / 2 * s := mul_le_mul_of_nonneg_right hw1 hs0.le
    have t3 : 0 ≤ s * φ ^ 2 := by positivity
    nlinarith
  have b1 := repair_edge hε hC1 hK0 hK1 hp hsI
  have b2 := repair_edge hε hC2 hK0 hK2 hp hsI
  have b3 := repair_edge hε hC3 hK0 hK3 hp hsI
  have b4 := repair_edge hε hC4 hK0 hK4 hp hsI
  rw [hcen] at b1 b2 b3 b4
  have f1 : Cab p' ≤ M := b1.trans (key _ _ c1 e1)
  have f2 : Cae p' ≤ M := b2.trans (key _ _ c2 e2)
  have f3 : Chb p' ≤ M := b3.trans (key _ _ c3 e3)
  have f4 : Che p' ≤ M := b4.trans (key _ _ c4 e4)
  -- 回退后的点组可行
  have hW : MaxLe (inHalf p'.1 p'.2.1 p'.2.2.1 p'.2.2.2) M := by
    rw [inHalf_hgt p']
    exact maxLe_ring8 hG' hah hbe f1 f2 f3 f4
  have hWc : Configuration (inHalf p'.1 p'.2.1 p'.2.2.1 p'.2.2.2) := by
    rw [inHalf_hgt p']
    exact hG'.config
  have hEP := hcap.2.2 _ hWc hW
  -- 能量
  have hcb : cen p ∈ Metric.ball base ε := by
    rw [Metric.mem_ball]
    exact lt_of_le_of_lt ((dist_cen_le p).trans (Metric.mem_closedBall.mp hp)) (by linarith)
  have hdiff : DifferentiableAt ℝ (F f) (cen p) :=
    (hF.contDiffAt (Metric.isOpen_ball.mem_nhds hcb)).differentiableAt (by norm_num)
  rw [hcen] at hdiff
  have hflat : fderiv ℝ (F f) (cen p) (dirW p) = 0 := by
    rw [hcen]
    exact DF_slice_zero hdiff (dirW p) rfl
  have b5 := repair_energy hε hF hK0 hKF hp hflat hsI
  have hEW : F f p' = Energy (dot f) (inHalf p'.1 p'.2.1 p'.2.2.1 p'.2.2.2) := rfl
  have hlt : K * ‖dirW p‖ ^ 2 * s < m * φ ^ 2 / 2 := by
    calc K * ‖dirW p‖ ^ 2 * s < m * (A * δ) / 2 * s := mul_lt_mul_of_pos_right hw2 hs0
      _ = m * φ ^ 2 / 2 := by rw [← hsA]; ring
  have : Energy (dot f) P ≤ Energy (dot f) P - m * φ ^ 2 / 2 + K * ‖dirW p‖ ^ 2 * s := by
    calc Energy (dot f) P ≤ F f p' := by rw [hEW]; exact hEP
      _ ≤ F f p + K * ‖dirW p‖ ^ 2 * s := b5
      _ ≤ _ := by linarith
  linarith

end notilt

/-! ## 参数的界 -/

theorem ring8_inner01 {a b h e c s : ℝ} (ha : a ^ 2 ≤ 1) (hb : b ^ 2 ≤ 1) (hh : h ^ 2 ≤ 1)
    (he : e ^ 2 ≤ 1) (hcs : c ^ 2 + s ^ 2 = 1) :
    ⟪ring8 a b h e c s 0, ring8 a b h e c s 1⟫ = Qp a b c ∧
      ⟪ring8 a b h e c s 1, ring8 a b h e c s 2⟫ = Qp h b s := by
  rw [ip_ring8 ha hb hh he hcs, ip_ring8 ha hb hh he hcs]
  exact ⟨rfl, rfl⟩

theorem params_bound {M δ C Ku ru Kψ rψ a b cc ss g1 g2 : ℝ}
    (hlu : ∀ M a : ℝ, |M - codeQ| < ru → |a - Real.sqrt codeQ| < ru →
      |parU (M, a)| ≤ Ku * max |M - codeQ| |a - Real.sqrt codeQ|)
    (hlψ : ∀ z : P5, dist z z0 < rψ → |parPsi z| ≤ Kψ * dist z z0)
    (hKu : 0 ≤ Ku) (hKψ : 0 ≤ Kψ) (hC : 0 < C) (hδ : 0 < δ) (hM : M = codeQ + δ)
    (d5a : δ < ru) (d5b : C * δ < ru) (d6 : (1 + 15 * C) * δ < rψ)
    (ha : |a - Real.sqrt codeQ| ≤ C * δ) (hb : |b - Real.sqrt codeQ| ≤ C * δ)
    (hg1 : |g1 - codeQ| ≤ 15 * C * δ) (hg2 : |g2 - codeQ| ≤ 15 * C * δ)
    (hcos : cosOf (M, a, b, g1, g2) = cc) (hsin : sinOf (M, a, b, g1, g2) = ss) :
    |parU (M, a)| + |parU (M, b)| + |Real.arctan ((ss - cc) / (ss + cc))| ≤
      (2 * Ku * (1 + C) + Kψ * (1 + 15 * C)) * δ := by
  have hMq : |M - codeQ| = δ := by rw [hM, add_sub_cancel_left, abs_of_pos hδ]
  have hmax : ∀ x : ℝ, |x - Real.sqrt codeQ| ≤ C * δ →
      max |M - codeQ| |x - Real.sqrt codeQ| ≤ (1 + C) * δ := by
    intro x hx
    rw [hMq]
    exact max_le (by nlinarith) (by nlinarith)
  have hu : |parU (M, a)| ≤ Ku * ((1 + C) * δ) :=
    (hlu M a (by rw [hMq]; exact d5a) (lt_of_le_of_lt ha d5b)).trans
      (mul_le_mul_of_nonneg_left (hmax a ha) hKu)
  have hv : |parU (M, b)| ≤ Ku * ((1 + C) * δ) :=
    (hlu M b (by rw [hMq]; exact d5a) (lt_of_le_of_lt hb d5b)).trans
      (mul_le_mul_of_nonneg_left (hmax b hb) hKu)
  have hz : dist ((M, a, b, g1, g2) : P5) z0 ≤ (1 + 15 * C) * δ := by
    apply dist_z0_le
    · rw [hMq]; nlinarith
    · exact ha.trans (by nlinarith)
    · exact hb.trans (by nlinarith)
    · exact hg1.trans (by nlinarith)
    · exact hg2.trans (by nlinarith)
  have hψ : |parPsi (M, a, b, g1, g2)| ≤ Kψ * ((1 + 15 * C) * δ) :=
    (hlψ _ (lt_of_le_of_lt hz d6)).trans (mul_le_mul_of_nonneg_left hz hKψ)
  have e : parPsi (M, a, b, g1, g2) = Real.arctan ((ss - cc) / (ss + cc)) := by
    unfold parPsi
    rw [hcos, hsin]
  rw [e] at hψ
  nlinarith

end Sphere.Proofs.M549Work
