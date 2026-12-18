import SphereWork.M545.FinalB

/-!
# M545：组合

对有限正谱 `f = c_f + ∑ w_j e^{λ_j t}`（在 `t < 1` 上），换用处处光滑的代表 `g`，它在构型上
给出相同的能量。固定由强制性、切向梯度、对偶方向、`inHalf` 的 Lipschitz 界和标准化的
连续性给出的常数，先取充分小的放宽量 `δ`（含 M537 的定位），再取充分大的罚项指数 `H`
（含 M507 的定位与指数小量）。全局极小构型的某个全等拷贝接近 `inHalf(q+δ, u, v, ψ)`，
由 `FinalB` 它有半转对称。
-/

noncomputable section
open scoped RealInnerProductSpace
open Filter Topology Finset

namespace Sphere.Work.M545
open Sphere Sphere.Tasks

theorem ev_mul_lt (K : ℝ) {r : ℝ} (hr : 0 < r) : ∀ᶠ δ in 𝓝[>] (0 : ℝ), K * δ < r := by
  have h : Tendsto (fun δ : ℝ => K * δ) (𝓝 (0 : ℝ)) (𝓝 (K * 0)) :=
    (continuous_const.mul continuous_id).tendsto 0
  rw [mul_zero] at h
  exact nhdsWithin_le_nhds (h.eventually (eventually_lt_nhds hr))

theorem height_le {δ x : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 10) (hx : |x| ≤ 1 / 10) :
    (Real.sqrt (codeQ + δ) * Real.exp x) ^ 2 ≤ 1 := by
  have hq := q_bounds
  have hM : 0 ≤ codeQ + δ := by linarith
  have e : (Real.sqrt (codeQ + δ) * Real.exp x) ^ 2 = (codeQ + δ) * Real.exp (x + x) := by
    rw [mul_pow, Real.sq_sqrt hM, Real.exp_add, sq]
  rw [e]
  have h2 : |x + x| ≤ 1 := by
    have := abs_add_le x x; linarith
  have h3 := Real.abs_exp_sub_one_le h2
  rw [abs_le] at h3
  have h4 : |x + x| ≤ 2 / 10 := by have := abs_add_le x x; linarith
  have h5 : Real.exp (x + x) ≤ 1.4 := by linarith [h3.2]
  nlinarith [Real.exp_pos (x + x)]

/-- 定位之后的数值核对。 -/
theorem final_X {k : ℕ} {w lam : Fin k → ℝ} {cf : ℝ} {g : ℝ → ℝ}
    (hg : ∀ t : ℝ, t < 1 → g t = cf + ∑ j, w j * expPot (lam j) t)
    (hpos : ∀ j, 0 < w j ∧ 0 < lam j)
    {K c0 ρc KT ρT K' Cu ρu εn ρn C0 C1 ρ1 c δ H u v ψ : ℝ}
    (hK : 0 ≤ K) (hc0 : 0 < c0)
    (hcoer : ∀ m : Points 8, dist m optEight < ρc → (∀ i, ‖m i‖ = 1) →
      (∀ i, m (i + 4) = tau (m i)) → ∀ v : Points 8, Tangent m v →
      (∀ i, v (i + 4) = -tau (v i)) → v 0 = 0 →
      c0 * ∑ i, ‖v i‖ ^ 2 ≤ Qf w lam (betaF w lam) m v + K * LA m v)
    (hKT : 0 ≤ KT)
    (hTgL : ∀ Y : Points 8, dist Y optEight < ρT →
      ∀ i, ‖Tg w lam (betaF w lam) Y i‖ ≤ KT * dist Y optEight)
    (hK' : 0 ≤ K') (hCu0 : 0 ≤ Cu)
    (hudL : ∀ Y : Points 8, dist Y optEight < ρu →
      (∀ m j, |edgeD Y (ud m Y) j (j + 2) - (if j = m then 1 else 0)| ≤
        K' * dist Y optEight) ∧ ∀ m, ‖ud m Y‖ ≤ Cu)
    (hnrmL : ∀ Y : Points 8, dist Y optEight < ρn →
      dist (nrm Y) optEight < εn ∧ sv Y ≠ 0 ∧ dv Y ≠ 0)
    (hεn : 0 < εn) (hεn1 : εn ≤ 1 / 8) (hεn2 : εn ≤ ρc / 10)
    (hεnS : 64 * K * (2 * (2 * εn)) ^ 4 + CL w lam (betaF w lam) * (2 * (2 * εn)) ≤ c0 / 2)
    (hC0 : 0 ≤ C0) (hC1 : 0 ≤ C1)
    (hlip : ∀ p : P4, dist p qbase < ρ1 →
      dist (inHalf p.1 p.2.1 p.2.2.1 p.2.2.2) optEight ≤ C1 * dist p qbase)
    (hβ : 0 < betaF w lam) (hc : 0 < c) (hδ : 0 < δ) (hδ1 : δ < 1 / 10)
    (hρ1δ : (1 + C0) * δ < ρ1) (hεnδ : C1 * (1 + C0) * δ < εn)
    (hdT : (C1 * (1 + C0) + 1) * δ < ρT) (hdu : (C1 * (1 + C0) + 1) * δ < ρu)
    (hdn : (C1 * (1 + C0) + 1) * δ < ρn) (hd2 : (C1 * (1 + C0) + 1) * δ < 2)
    (hA1sq : (8 * (C1 * (1 + C0) + 1) ^ 2) * δ < 1)
    (hA2δ : (C1 + (C1 * (1 + C0) + 1)) * δ < 2)
    (hsm2 : (2 * (2 * (C1 + (C1 * (1 + C0) + 1)) ^ 2 + 16 * Cu +
      32 * (C1 + (C1 * (1 + C0) + 1)) ^ 2 * Cu)) * δ < 1)
    (hEcδ : Ecc w lam KT K' Cu (C1 * (1 + C0) + 1) (C1 + (C1 * (1 + C0) + 1)) * δ <
      betaF w lam / 2)
    (hEPδ : (64 * Ecc w lam KT K' Cu (C1 * (1 + C0) + 1) (C1 + (C1 * (1 + C0) + 1)) +
      8 * Pcc w lam KT K' Cu (C1 * (1 + C0) + 1) (C1 + (C1 * (1 + C0) + 1))) * δ < c0 / 2)
    (hH : 0 < H) (hHK : 4 * K / betaF w lam ≤ H)
    (hexp : c * Real.exp (-(H * (δ / 2))) ≤ δ ^ 2)
    (hb : |u| + |v| + |ψ| ≤ C0 * δ) (hC0δ : C0 * δ < 1 / 10)
    {Y : Points 8} (hYmin : Minimum (dot (cappedPot g (codeQ + δ) c H)) Y)
    (hdist : dist (inHalf (codeQ + δ) u v ψ) Y < δ ^ 2 / 2) : HasHalfTurn Y := by
  set A1 := C1 * (1 + C0) + 1 with hA1def
  set A2 := C1 + A1 with hA2def
  have hA1 : 0 ≤ A1 := by positivity
  have hA2 : 0 ≤ A2 := by positivity
  have hq := q_bounds
  have hδ0 : 0 ≤ δ := hδ.le
  have hδ1' : δ ≤ 1 / 10 := hδ1.le
  have hu : |u| ≤ 1 / 10 := by linarith [abs_nonneg v, abs_nonneg ψ]
  have hv : |v| ≤ 1 / 10 := by linarith [abs_nonneg u, abs_nonneg ψ]
  have hu' : |-u| ≤ 1 / 10 := by rw [abs_neg]; exact hu
  have hv' : |-v| ≤ 1 / 10 := by rw [abs_neg]; exact hv
  have hWn : ∀ i, ‖inHalf (codeQ + δ) u v ψ i‖ = 1 := by
    intro i
    rw [inHalf_ring8]
    exact ring8_norm (height_le hδ0 hδ1' hu) (height_le hδ0 hδ1' hv) (height_le hδ0 hδ1' hu')
      (height_le hδ0 hδ1' hv') (Real.cos_sq_add_sin_sq _) i
  have hWA : ∀ m, ⟪inHalf (codeQ + δ) u v ψ m, inHalf (codeQ + δ) u v ψ (m + 2)⟫ =
      codeQ + δ :=
    fun m => inHalf_A (by linarith) (height_le hδ0 hδ1' hu) (height_le hδ0 hδ1' hv)
      (height_le hδ0 hδ1' hu') (height_le hδ0 hδ1' hv') m
  have hpW : dist ((codeQ + δ, u, v, ψ) : P4) qbase ≤ (1 + C0) * δ := by
    have := dist_qbase_le δ u v ψ
    rw [abs_of_pos hδ] at this
    linarith
  have hWO' : dist (inHalf (codeQ + δ) u v ψ) optEight ≤ C1 * ((1 + C0) * δ) :=
    (hlip _ (lt_of_le_of_lt hpW hρ1δ)).trans (mul_le_mul_of_nonneg_left hpW hC1)
  have hpB : dist ((codeQ + δ, (0 : ℝ), (0 : ℝ), (0 : ℝ)) : P4) qbase ≤ δ := by
    have := dist_qbase_le δ 0 0 0
    rw [abs_of_pos hδ] at this
    simpa using this
  have hC0d : 0 ≤ C0 * δ := mul_nonneg hC0 hδ0
  have hδρ1 : δ < ρ1 := by linarith only [hρ1δ, hC0d]
  have hBO' : dist (inHalf (codeQ + δ) 0 0 0) optEight ≤ C1 * δ :=
    (hlip _ (lt_of_le_of_lt hpB hδρ1)).trans (mul_le_mul_of_nonneg_left hpB hC1)
  have e1 : C1 * ((1 + C0) * δ) = C1 * (1 + C0) * δ := by ring
  have hWO : dist (inHalf (codeQ + δ) u v ψ) optEight ≤ εn := by
    linarith only [hWO', hεnδ, e1]
  have hδsq : δ ^ 2 / 2 ≤ δ := by nlinarith
  have hWO2 : dist (inHalf (codeQ + δ) u v ψ) optEight + δ ^ 2 / 2 ≤ A1 * δ := by
    have e2 : A1 * δ = C1 * (1 + C0) * δ + δ := by rw [hA1def]; ring
    linarith only [hWO', e1, e2, hδsq]
  have hBO : dist (inHalf (codeQ + δ) 0 0 0) optEight + A1 * δ ≤ A2 * δ := by
    have e3 : A2 * δ = C1 * δ + A1 * δ := by rw [hA2def]; ring
    linarith only [hBO', e3]
  have hdδ : 2 * (A1 * δ) ^ 2 ≤ δ / 4 := by
    have e4 : 2 * (A1 * δ) ^ 2 = δ / 4 * ((8 * A1 ^ 2) * δ) := by ring
    have := mul_le_mul_of_nonneg_left hA1sq.le (show 0 ≤ δ / 4 by positivity)
    linarith only [e4, this]
  have hsmall2 : 2 * (A2 * δ) ^ 2 + 16 * ((δ ^ 2 + 2 * (A2 * δ) ^ 2) * Cu) ≤ δ / 2 := by
    have e5 : 2 * (A2 * δ) ^ 2 + 16 * ((δ ^ 2 + 2 * (A2 * δ) ^ 2) * Cu) =
        δ / 2 * ((2 * (2 * A2 ^ 2 + 16 * Cu + 32 * A2 ^ 2 * Cu)) * δ) := by ring
    have := mul_le_mul_of_nonneg_left hsm2.le (show 0 ≤ δ / 2 by positivity)
    linarith only [e5, this]
  have hHK' : K ≤ H * betaF w lam / 4 := by
    rw [div_le_iff₀ hβ] at hHK; linarith only [hHK]
  have hEc : δ * Ecc w lam KT K' Cu A1 A2 ≤ betaF w lam / 2 := by
    rw [mul_comm]; exact hEcδ.le
  have hEP : 64 * (δ * Ecc w lam KT K' Cu A1 A2) + 8 * (δ * Pcc w lam KT K' Cu A1 A2) <
      c0 / 2 := by
    have e6 : 64 * (δ * Ecc w lam KT K' Cu A1 A2) + 8 * (δ * Pcc w lam KT K' Cu A1 A2) =
        (64 * Ecc w lam KT K' Cu A1 A2 + 8 * Pcc w lam KT K' Cu A1 A2) * δ := by ring
    rw [e6]; exact hEPδ
  exact local_step hg hpos hK hc0 hcoer hKT hTgL hK' hCu0 hudL hnrmL hεn (by linarith)
    (by linarith) hεnS hA1 hA2 hβ hc hδ hδ1' hWn hWA hWO hWO2 hBO hdT hdu hdn hd2.le hdδ
    hA2δ.le hsmall2 hEc hEP hH hHK' hexp hYmin hdist.le

theorem m545 (hM507 : M507) (hM535 : M535) (hM537 : M537) : M545 := by
  intro k f c hfs hc
  obtain ⟨hk, w, lam, cf, hpos, hf⟩ := hfs
  -- 光滑代表
  set g : ℝ → ℝ := gsum w lam cf with hgdef
  have hg : ∀ t : ℝ, t < 1 → g t = cf + ∑ j, w j * expPot (lam j) t := fun t _ => rfl
  have hgc : Continuous g := by rw [hgdef]; unfold gsum; fun_prop
  have hgfs : FiniteSpectrum g k := ⟨hk, w, lam, cf, hpos, hg⟩
  have hmin_tr : ∀ M H : ℝ, ∀ X : Points 8, Minimum (dot (cappedPot f M c H)) X →
      Minimum (dot (cappedPot g M c H)) X := by
    intro M H X hX
    have heq : ∀ Y : Points 8, Configuration Y →
        Energy (dot (cappedPot f M c H)) Y = Energy (dot (cappedPot g M c H)) Y := by
      intro Y hY
      unfold Energy dot cappedPot
      refine sum_congr rfl fun i _ => sum_congr rfl fun j hj => ?_
      have ht := inner_lt_one (hY.2 i) (hY.2 j) (hY.1.ne (mem_filter.mp hj).2.ne)
      rw [hf _ ht, hg _ ht]
    refine ⟨hX.1, fun Y hY => ?_⟩
    rw [← heq X hX.1, ← heq Y hY]
    exact hX.2 Y hY
  set β := betaF w lam with hβdef
  have hβ : 0 < β := betaF_pos hM535 hk hpos
  -- 常数
  obtain ⟨K, c0, ρc, hK, hc0, hρc, hcoer⟩ := coerc hM535 hg hpos hk
  obtain ⟨KT, ρT, hKT, hρT, hTgL⟩ := Tg_lip hM535 hg hpos
  obtain ⟨K', Cu, ρu, hK', hCu0, hρu, hudL⟩ := ud_near
  obtain ⟨C1, ρ1, hC1, hρ1, hlip⟩ := inHalf_lip
  obtain ⟨C0, hC0, hev537⟩ := hM537 k g hgfs
  have hCL : 0 ≤ CL w lam β := by
    unfold CL
    have a1 := (fddd_bound w lam hpos (le_refl (1 : ℝ))).1.trans
      (fddd_bound w lam hpos (le_refl (1 : ℝ))).2
    have a2 := (fdd_bound w lam hpos (le_refl (1 : ℝ))).1.trans
      (fdd_bound w lam hpos (le_refl (1 : ℝ))).2
    have a3 := fm_nonneg hpos
    positivity
  set εn := min (1 / 8) (min (ρc / 10) (c0 / (16 * (64 * K + CL w lam β) + 16))) with hεndef
  have hεn : 0 < εn := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hεn1 : εn ≤ 1 / 8 := min_le_left _ _
  have hεn2 : εn ≤ ρc / 10 := (min_le_right _ _).trans (min_le_left _ _)
  have hεn3 : εn ≤ c0 / (16 * (64 * K + CL w lam β) + 16) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hεnS : 64 * K * (2 * (2 * εn)) ^ 4 + CL w lam β * (2 * (2 * εn)) ≤ c0 / 2 := by
    have h4 : (2 * (2 * εn)) ^ 4 ≤ 2 * (2 * εn) := by
      have h0 : 0 ≤ 2 * (2 * εn) := by positivity
      have h1 : 2 * (2 * εn) ≤ 1 := by linarith
      have := pow_le_pow_of_le_one h0 h1 (show 1 ≤ 4 by norm_num)
      simpa using this
    have h5 : (64 * K + CL w lam β) * (4 * εn) ≤ c0 / 4 := by
      have hD : 0 < 16 * (64 * K + CL w lam β) + 16 := by positivity
      rw [le_div_iff₀ hD] at hεn3
      nlinarith
    nlinarith
  -- 标准化的连续性
  have hnev : ∀ᶠ Y in 𝓝 optEight, dist (nrm Y) optEight < εn ∧ sv Y ≠ 0 ∧ dv Y ≠ 0 := by
    have h1 : ∀ᶠ Y in 𝓝 optEight, dist (nrm Y) optEight < εn :=
      nrm_tendsto.eventually (Metric.ball_mem_nhds optEight hεn)
    filter_upwards [h1, near_frame] with Y a b
    exact ⟨a, b.1, b.2.1⟩
  obtain ⟨ρn, hρn, hnrmB⟩ := Metric.eventually_nhds_iff.mp hnev
  have hnrmL : ∀ Y : Points 8, dist Y optEight < ρn →
      dist (nrm Y) optEight < εn ∧ sv Y ≠ 0 ∧ dv Y ≠ 0 := fun Y hY => hnrmB hY
  -- 尺度常数
  set A1 := C1 * (1 + C0) + 1 with hA1def
  set A2 := C1 + A1 with hA2def
  have hA1 : 0 ≤ A1 := by positivity
  have hA2 : 0 ≤ A2 := by positivity
  set Ec := Ecc w lam KT K' Cu A1 A2 with hEcdef
  set Pc := Pcc w lam KT K' Cu A1 A2 with hPcdef
  -- 放宽量的条件
  have hδev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ ∧ δ < 1 / 10 ∧ (1 + C0) * δ < ρ1 ∧
      C1 * (1 + C0) * δ < εn ∧ A1 * δ < ρT ∧ A1 * δ < ρu ∧ A1 * δ < ρn ∧ A1 * δ < 2 ∧
      (8 * A1 ^ 2) * δ < 1 ∧ A2 * δ < 2 ∧
      (2 * (2 * A2 ^ 2 + 16 * Cu + 32 * A2 ^ 2 * Cu)) * δ < 1 ∧ Ec * δ < β / 2 ∧
      (64 * Ec + 8 * Pc) * δ < c0 / 2 ∧ C0 * δ < 1 / 10 := by
    filter_upwards [self_mem_nhdsWithin, ev_mul_lt 1 (show (0 : ℝ) < 1 / 10 by norm_num),
      ev_mul_lt (1 + C0) hρ1, ev_mul_lt (C1 * (1 + C0)) hεn, ev_mul_lt A1 hρT,
      ev_mul_lt A1 hρu, ev_mul_lt A1 hρn, ev_mul_lt A1 (show (0 : ℝ) < 2 by norm_num),
      ev_mul_lt (8 * A1 ^ 2) one_pos, ev_mul_lt A2 (show (0 : ℝ) < 2 by norm_num),
      ev_mul_lt (2 * (2 * A2 ^ 2 + 16 * Cu + 32 * A2 ^ 2 * Cu)) one_pos,
      ev_mul_lt Ec (show 0 < β / 2 by positivity),
      ev_mul_lt (64 * Ec + 8 * Pc) (show 0 < c0 / 2 by positivity),
      ev_mul_lt C0 (show (0 : ℝ) < 1 / 10 by norm_num)] with δ h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
      h10 h11 h12 h13
    exact ⟨h0, by linarith, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
  filter_upwards [hδev, hev537] with δ hδc h537
  obtain ⟨hδ, hδ1, hρ1δ, hεnδ, hdT, hdu, hdn, hd2, hA1sq, hA2δ, hsm2, hEcδ, hEPδ, hC0δ⟩ := hδc
  set M := codeQ + δ with hM
  have hq := q_bounds
  have hδ0 : 0 ≤ δ := hδ.le
  have hδ1' : δ ≤ 1 / 10 := hδ1.le
  -- 定位集合
  set S : Set (Points 8) := {W | ∃ u v ψ : ℝ, |u| + |v| + |ψ| ≤ C0 * δ ∧ W = inHalf M u v ψ}
    with hSdef
  have hS : ∀ X : Points 8, capMin g M X → ∃ W ∈ S, shape X = shape W := by
    intro X hX
    obtain ⟨u, v, ψ, hb, hsh⟩ := h537 X hX
    exact ⟨inHalf M u v ψ, ⟨u, v, ψ, hb, rfl⟩, hsh⟩
  have hloc := localize hM507 hgc hc (show M < 1 by linarith) (base_config hδ0 hδ1')
    (base_maxLe hδ0 hδ1') hS (show 0 < δ ^ 2 / 2 by positivity)
  -- 罚项指数的条件
  have hexpT : Tendsto (fun H : ℝ => c * Real.exp (-(H * (δ / 2)))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun H : ℝ => H * (δ / 2)) atTop atTop :=
      tendsto_id.atTop_mul_const (by positivity)
    have h2 := Real.tendsto_exp_neg_atTop_nhds_zero.comp h1
    have h3 := h2.const_mul c
    rw [mul_zero] at h3
    exact h3
  filter_upwards [hloc, eventually_gt_atTop (0 : ℝ),
    eventually_ge_atTop (4 * K / β), hexpT.eventually (eventually_le_nhds (show 0 < δ ^ 2 by
      positivity))] with H hlocH hH hHK hexp
  intro X hX
  have hXg := hmin_tr M H X hX
  obtain ⟨W, ⟨u, v, ψ, hb, rfl⟩, Y, hYs, hYc, hdist⟩ := hlocH X hXg
  have hYmin : Minimum (dot (cappedPot g M c H)) Y := minimum_shape hXg hYs.symm
  have hY := final_X hg hpos hK hc0 hcoer hKT hTgL hK' hCu0 hudL hnrmL hεn hεn1 hεn2 hεnS hC0.le
    hC1 hlip hβ hc hδ hδ1 hρ1δ hεnδ hdT hdu hdn hd2 hA1sq hA2δ hsm2 hEcδ hEPδ hH hHK hexp hb
    hC0δ hYmin hdist
  exact hasHalfTurn_of_shape hYs.symm hY

end Sphere.Work.M545
