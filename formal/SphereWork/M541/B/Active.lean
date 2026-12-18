import SphereWork.M541.B.Moves

/-!
# M541（B）：两条近端约束都取等

若受限最低者的代表有 `u ≥ v ≥ 0` 且某条近端边有余量，则沿对应方向稍作移动后仍可行，
能量却严格下降，与极小性矛盾。
本文件复制自本人已合并的 `SphereWork/M538/` 同名文件（PR #820）。
-/

noncomputable section
open Filter Topology

namespace Sphere.Work.M541.B
open Sphere Sphere.Tasks

/-- 编码点附近的局部条件成立。 -/
theorem localOK_exists {f : ℝ → ℝ} (hf : ∀ t < 1, ContDiffAt ℝ 2 f t)
    (hneg : heightCoef f codeQ < 0) : ∃ ε, LocalOK f ε := by
  obtain ⟨ε0, hε0, hgood, hsm⟩ := F_ball hf
  have hb : base ∈ Metric.ball base ε0 := Metric.mem_ball_self hε0
  obtain ⟨hx, hy⟩ := base_D2 Metric.isOpen_ball hsm hb
  have cx := (cont_D2 hsm Metric.isOpen_ball wx).continuousAt (Metric.isOpen_ball.mem_nhds hb)
  have cy := (cont_D2 hsm Metric.isOpen_ball wy).continuousAt (Metric.isOpen_ball.mem_nhds hb)
  have ex : ∀ᶠ p in 𝓝 base, fderiv ℝ (fderiv ℝ (F f)) p wx wx < 0 :=
    cx.eventually_lt continuousAt_const
      (by show fderiv ℝ (fderiv ℝ (F f)) base wx wx < 0; rw [hx]; exact hneg)
  have ey : ∀ᶠ p in 𝓝 base, fderiv ℝ (fderiv ℝ (F f)) p wy wy < 0 :=
    cy.eventually_lt continuousAt_const
      (by show fderiv ℝ (fderiv ℝ (F f)) base wy wy < 0; rw [hy]; exact hneg)
  obtain ⟨ε2, hε2, h2⟩ := Metric.eventually_nhds_iff.mp (ex.and ey)
  refine ⟨min (min ε0 ε2) (1 / 2), ⟨by positivity, min_le_right _ _, ?_, ?_, ?_, ?_⟩⟩
  · intro p hp
    exact hgood p (lt_of_lt_of_le hp ((min_le_left _ _).trans (min_le_left _ _)))
  · exact hsm.mono (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)))
  · intro p hp
    exact (h2 (lt_of_lt_of_le hp ((min_le_left _ _).trans (min_le_right _ _)))).1
  · intro p hp
    exact (h2 (lt_of_lt_of_le hp ((min_le_left _ _).trans (min_le_right _ _)))).2

/-! ## 高度的移动 -/

theorem hH_shift (M u v ψ v' ψ' d : ℝ) :
    hH (M, u + d, v', ψ') = hH (M, u, v, ψ) / Real.exp d := by
  simp only [hH]; rw [neg_add, Real.exp_add, Real.exp_neg d]; field_simp

theorem hB_shift (M u v ψ u' ψ' d : ℝ) :
    hB (M, u', v + d, ψ') = hB (M, u, v, ψ) * Real.exp d := by
  simp only [hB]; rw [Real.exp_add]; ring

theorem hE_shift (M u v ψ u' ψ' d : ℝ) :
    hE (M, u', v - d, ψ') = hE (M, u, v, ψ) * Real.exp d := by
  simp only [hE]; rw [neg_sub, sub_eq_add_neg, add_comm, Real.exp_add]; ring

/-! ## 极小者的近端边 -/

theorem contacts_le {f : ℝ → ℝ} {M : ℝ} {p : P4}
    (hG : Good (hA p) (hB p) (hH p) (hE p) (hC p) (hS p))
    (hmin : capMin f M (inHalf p.1 p.2.1 p.2.2.1 p.2.2.2)) :
    Qp (hH p) (hE p) (hC p) ≤ M ∧ Qp (hH p) (hB p) (hS p) ≤ M := by
  obtain ⟨-, hmax, -⟩ := hmin
  rw [inHalf_hgt] at hmax
  have h23 := hmax 2 3 (by decide)
  have h12 := hmax 1 2 (by decide)
  rw [hG.ip] at h23 h12
  simp only [tab] at h23 h12
  simp at h23 h12
  exact ⟨h23, h12⟩

theorem cont_shift_x (M u v ψ : ℝ) :
    Continuous (fun d : ℝ => Qp (hH (M, u + d, v + d, ψ)) (hE (M, u + d, v + d, ψ))
      (hC (M, u + d, v + d, ψ))) := by
  have hl : Continuous (fun d : ℝ => ((M, u + d, v + d, ψ) : P4)) := by fun_prop
  exact (cont_Qp cont_hH cont_hE cont_hC).comp hl

theorem cont_shift_y (M u v ψ : ℝ) :
    Continuous (fun d : ℝ => Qp (hH (M, u + d, v - d, ψ)) (hB (M, u + d, v - d, ψ))
      (hS (M, u + d, v - d, ψ))) := by
  have hl : Continuous (fun d : ℝ => ((M, u + d, v - d, ψ) : P4)) := by fun_prop
  exact (cont_Qp cont_hH cont_hB cont_hS).comp hl

/-- 连续函数在零处严格小于 `M` 则在某个小正数处仍如此。 -/
theorem small_pos {g : ℝ → ℝ} {M ε : ℝ} (hg : Continuous g) (h0 : g 0 < M) (hε : 0 < ε) :
    ∃ d, 0 < d ∧ d < ε ∧ g d < M := by
  have := hg.continuousAt.eventually_lt continuousAt_const h0
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp this
  refine ⟨min (δ / 2) (ε / 2), by positivity, by
    have := min_le_right (δ / 2) (ε / 2); linarith, hball ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
  have := min_le_left (δ / 2) (ε / 2); linarith

section active
variable {f : ℝ → ℝ} {ε : ℝ}

theorem p_dist {M ψ : ℝ} (hε : 0 < ε) (hM : |M - codeQ| < ε / 8)
    (hψ : |ψ| < ε / 8) {a b : ℝ} (ha : |a| < ε / 2) (hb : |b| < ε / 2) :
    dist ((M, a, b, ψ) : P4) base < ε :=
  dist_base_lt (by simp only; linarith) (by simp only; linarith) (by simp only; linarith)
    (by simp only; linarith)

/-- 第一条近端边取等。 -/
theorem active_x (hL : LocalOK f ε) {M u v ψ : ℝ} (hM : |M - codeQ| < ε / 8)
    (hu : |u| < ε / 8) (hv : |v| < ε / 8) (hψ : |ψ| < ε / 8) (hv0 : 0 ≤ v) (hvu : v ≤ u)
    (hmin : capMin f M (inHalf M u v ψ)) :
    Qp (hH (M, u, v, ψ)) (hE (M, u, v, ψ)) (hC (M, u, v, ψ)) = M := by
  have hε := hL.pos
  have hu' := abs_lt.mp hu; have hv' := abs_lt.mp hv
  have hG := hL.good (M, u, v, ψ) (p_dist hε hM hψ (by rw [abs_lt]; constructor <;> linarith)
    (by rw [abs_lt]; constructor <;> linarith))
  obtain ⟨c1, c2⟩ := contacts_le (p := (M, u, v, ψ)) hG hmin
  by_contra hne
  have hlt := lt_of_le_of_ne c1 hne
  obtain ⟨d, hd0, hd1, hdC⟩ := small_pos (cont_shift_x M u v ψ) (by simpa using hlt)
    (show 0 < ε / 8 by positivity)
  set p1 : P4 := (M, u + d, v + d, ψ) with hp1
  have hG1 := hL.good p1 (p_dist hε hM hψ (by rw [abs_lt]; constructor <;> linarith)
    (by rw [abs_lt]; constructor <;> linarith))
  have hM0 : 0 ≤ M := (hG.M_pos (hAH (M, u, v, ψ) hG.p1_pos.le)).le
  have hah : hA p1 * hH p1 = M := hAH p1 hM0
  have hbe : hB p1 * hE p1 = M := hBE p1 hM0
  -- 第二条近端边不增
  have hc2 : Qp (hH p1) (hB p1) (hS p1) ≤ M := by
    rw [hp1, hH_shift M u v ψ (v + d) ψ d, hB_shift M u v ψ (u + d) ψ d]
    refine le_trans (Qp_shift hG.ph hG.pb (Real.one_le_exp hd0.le) ?_ hG.sh ?_ hG.ps.le) c2
    · simp only [hH, hB]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (Real.sqrt_nonneg _)
    · rw [← hB_shift M u v ψ (u + d) ψ d]; exact hG1.sb
  have hab : M ≤ hA p1 * hB p1 := by
    rw [hAB p1 hM0]
    have : (1 : ℝ) ≤ Real.exp (p1.2.1 + p1.2.2.1) := Real.one_le_exp (by simp [hp1]; linarith)
    nlinarith
  have hmax : MaxLe (inHalf M (u + d) (v + d) ψ) M := by
    have := maxLe_ring8 hG1 hah hbe ((mono_cos hG1 hah hbe hab).trans hdC.le)
      ((mono_sin hG1 hah hbe (hB_le_hA (by simp [hp1]; linarith))).trans hc2) hc2 hdC.le
    show MaxLe (inHalf p1.1 p1.2.1 p1.2.2.1 p1.2.2.2) M
    rw [inHalf_hgt]; exact this
  have hcfg : Configuration (inHalf M (u + d) (v + d) ψ) := by
    show Configuration (inHalf p1.1 p1.2.1 p1.2.2.1 p1.2.2.2)
    rw [inHalf_hgt]; exact hG1.config
  have hle := hmin.2.2 _ hcfg hmax
  have hdown := move_x hL hM hu hv hψ hv0 hvu hd0 hd1
  simp only [F] at hdown
  linarith

/-- 第二条近端边取等。 -/
theorem active_y (hL : LocalOK f ε) {M u v ψ : ℝ} (hM : |M - codeQ| < ε / 8)
    (hu : |u| < ε / 8) (hv : |v| < ε / 8) (hψ : |ψ| < ε / 8) (hv0 : 0 ≤ v) (hvu : v ≤ u)
    (hmin : capMin f M (inHalf M u v ψ)) :
    Qp (hH (M, u, v, ψ)) (hB (M, u, v, ψ)) (hS (M, u, v, ψ)) = M := by
  have hε := hL.pos
  have hu' := abs_lt.mp hu; have hv' := abs_lt.mp hv
  have hG := hL.good (M, u, v, ψ) (p_dist hε hM hψ (by rw [abs_lt]; constructor <;> linarith)
    (by rw [abs_lt]; constructor <;> linarith))
  obtain ⟨c1, c2⟩ := contacts_le (p := (M, u, v, ψ)) hG hmin
  by_contra hne
  have hlt := lt_of_le_of_ne c2 hne
  obtain ⟨d, hd0, hd1, hdC⟩ := small_pos (cont_shift_y M u v ψ) (by simpa using hlt)
    (show 0 < ε / 8 by positivity)
  set p1 : P4 := (M, u + d, v - d, ψ) with hp1
  have hG1 := hL.good p1 (p_dist hε hM hψ (by rw [abs_lt]; constructor <;> linarith)
    (by rw [abs_lt]; constructor <;> linarith))
  have hM0 : 0 ≤ M := (hG.M_pos (hAH (M, u, v, ψ) hG.p1_pos.le)).le
  have hah : hA p1 * hH p1 = M := hAH p1 hM0
  have hbe : hB p1 * hE p1 = M := hBE p1 hM0
  -- 第一条近端边不增
  have hc1 : Qp (hH p1) (hE p1) (hC p1) ≤ M := by
    rw [hp1, hH_shift M u v ψ (v - d) ψ d, hE_shift M u v ψ (u + d) ψ d]
    refine le_trans (Qp_shift hG.ph hG.pe (Real.one_le_exp hd0.le) ?_ hG.sh ?_ hG.pc.le) c1
    · simp only [hH, hE]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (Real.sqrt_nonneg _)
    · rw [← hE_shift M u v ψ (u + d) ψ d]; exact hG1.se
  have hab : M ≤ hA p1 * hB p1 := by
    rw [hAB p1 hM0]
    have : (1 : ℝ) ≤ Real.exp (p1.2.1 + p1.2.2.1) := Real.one_le_exp (by simp [hp1]; linarith)
    nlinarith
  have hmax : MaxLe (inHalf M (u + d) (v - d) ψ) M := by
    have := maxLe_ring8 hG1 hah hbe ((mono_cos hG1 hah hbe hab).trans hc1)
      ((mono_sin hG1 hah hbe (hB_le_hA (by simp [hp1]; linarith))).trans hdC.le) hdC.le hc1
    show MaxLe (inHalf p1.1 p1.2.1 p1.2.2.1 p1.2.2.2) M
    rw [inHalf_hgt]; exact this
  have hcfg : Configuration (inHalf M (u + d) (v - d) ψ) := by
    show Configuration (inHalf p1.1 p1.2.1 p1.2.2.1 p1.2.2.2)
    rw [inHalf_hgt]; exact hG1.config
  have hle := hmin.2.2 _ hcfg hmax
  have hdown := move_y hL hM hu hv hψ hvu hd0 hd1
  simp only [F] at hdown
  linarith

end active

end Sphere.Work.M541.B
