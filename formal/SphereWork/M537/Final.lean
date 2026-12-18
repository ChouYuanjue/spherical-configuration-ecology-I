import SphereWork.M537.Half
import SphereWork.M537.Local

/-!
# M537：组合

先由 M519、M534 把约束极小者标号旋转到离编码 `Cδ` 以内；在这样的点组上，
八条步距二边全取 `M`，标准化后倾斜角为零，点组就是 `inHalf M u v ψ`，
三个参数由高度、两条跨环内积经局部 Lipschitz 的参数读出给出 `O(δ)` 界。
-/

noncomputable section
open scoped RealInnerProductSpace
open Filter Topology

namespace Sphere.Work.M537
open Sphere Sphere.Tasks

/-- 有限指数和在小于一处二阶光滑。 -/
theorem smooth_f {k : ℕ} {f : ℝ → ℝ} {w lam : Fin k → ℝ} {c : ℝ}
    (hf : ∀ t : ℝ, t < 1 → f t = c + ∑ j, w j * expPot (lam j) t) :
    ∀ t < 1, ContDiffAt ℝ 2 f t := by
  intro t ht
  have h : ContDiffAt ℝ 2 (gsum w lam c) t := by unfold gsum; fun_prop
  exact h.congr_of_eventuallyEq (f_eq_near hf ht)

theorem ev_mul_lt (K : ℝ) {r : ℝ} (hr : 0 < r) : ∀ᶠ δ in 𝓝[>] (0 : ℝ), K * δ < r := by
  have ht : Tendsto (fun δ : ℝ => K * δ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have : Tendsto (fun δ : ℝ => K * δ) (𝓝 (0 : ℝ)) (𝓝 (K * 0)) :=
      (continuous_const.mul continuous_id).tendsto 0
    rw [mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  exact ht.eventually (eventually_lt_nhds hr)

/-! ## 数值小引理 -/

theorem close_facts {x r : ℝ} (h : |x - Real.sqrt codeQ| ≤ r) (hr : r < 1 / 10) :
    0.41 < x ∧ x < 0.62 ∧ x ^ 2 < 1 := by
  have hz := sqrt_q_bounds
  obtain ⟨h1, h2⟩ := abs_le.mp h
  exact ⟨by linarith, by linarith, by nlinarith⟩

theorem div_sq_lt_one {M x : ℝ} (hM0 : 0 < M) (hM1 : M < 0.3) (hx : 0.41 < x) :
    (M / x) ^ 2 < 1 := by
  have hx0 : 0 < x := by linarith
  have h1 : M / x < 1 := by rw [div_lt_one hx0]; linarith
  have h2 : 0 < M / x := div_pos hM0 hx0
  nlinarith

theorem phi_sq_le {φ C δ A : ℝ} (hφ0 : 0 ≤ φ) (hφr : φ ≤ 13 * (C * δ)) (hδ : 0 < δ)
    (d8 : 169 * C ^ 2 * δ < 2) (hA2 : 2 ≤ A) : φ ^ 2 ≤ A * δ := by
  have h1 : φ ^ 2 ≤ (13 * (C * δ)) ^ 2 := pow_le_pow_left₀ hφ0 hφr 2
  have h2 : (13 * (C * δ)) ^ 2 = (169 * C ^ 2 * δ) * δ := by ring
  have h3 : (169 * C ^ 2 * δ) * δ ≤ 2 * δ := mul_le_mul_of_nonneg_right d8.le hδ.le
  have h4 : 2 * δ ≤ A * δ := mul_le_mul_of_nonneg_right hA2 hδ.le
  linarith

theorem w_bounds {K x Kp δ m A : ℝ} (hK0 : 0 ≤ K) (hx0 : 0 ≤ x) (hx : x ≤ Kp * δ)
    (hδ : 0 < δ) (d9 : K * Kp ^ 2 * δ < 1) (d10 : K * Kp ^ 2 * δ < m) (hA2 : 2 ≤ A) :
    K * x ^ 2 ≤ A * δ / 2 ∧ K * x ^ 2 < m * (A * δ) / 2 := by
  have h1 : x ^ 2 ≤ (Kp * δ) ^ 2 := pow_le_pow_left₀ hx0 hx 2
  have h2 : K * x ^ 2 ≤ (K * Kp ^ 2 * δ) * δ := by
    calc K * x ^ 2 ≤ K * (Kp * δ) ^ 2 := mul_le_mul_of_nonneg_left h1 hK0
      _ = (K * Kp ^ 2 * δ) * δ := by ring
  have h3 : (K * Kp ^ 2 * δ) * δ < 1 * δ := mul_lt_mul_of_pos_right d9 hδ
  have h4 : (K * Kp ^ 2 * δ) * δ < m * δ := mul_lt_mul_of_pos_right d10 hδ
  have hm : 0 < m := lt_of_le_of_lt (by positivity) d10
  have h5 : m * δ ≤ m * (A * δ) / 2 := by
    have := mul_nonneg (mul_nonneg hm.le hδ.le) (sub_nonneg.mpr hA2)
    nlinarith [this]
  have h6 : 1 * δ ≤ A * δ / 2 := by
    have := mul_nonneg hδ.le (sub_nonneg.mpr hA2)
    nlinarith [this]
  exact ⟨by linarith, by linarith⟩

theorem norm_dirW_le (M u v ψ : ℝ) : ‖dirW ((M, u, v, ψ) : P4)‖ ≤ |u| + |v| + |ψ| := by
  simp only [dirW, Prod.norm_def, Real.norm_eq_abs, norm_zero]
  refine max_le (by positivity) (max_le ?_ (max_le ?_ ?_))
  · linarith [abs_nonneg v, abs_nonneg ψ]
  · linarith [abs_nonneg u, abs_nonneg ψ]
  · linarith [abs_nonneg u, abs_nonneg v]

theorem mem_ball_param {M u v ψ δ ε : ℝ} (hMq : |M - codeQ| = δ) (h1 : δ ≤ ε / 2)
    (h2 : |u| + |v| + |ψ| ≤ ε / 2) :
    ((M, u, v, ψ) : P4) ∈ Metric.closedBall base (ε / 2) := by
  rw [Metric.mem_closedBall]
  simp only [base, Prod.dist_eq, Real.dist_eq, sub_zero]
  rw [hMq]
  have a1 : |u| ≤ ε / 2 := by linarith [abs_nonneg v, abs_nonneg ψ]
  have a2 : |v| ≤ ε / 2 := by linarith [abs_nonneg u, abs_nonneg ψ]
  have a3 : |ψ| ≤ ε / 2 := by linarith [abs_nonneg u, abs_nonneg v]
  exact max_le h1 (max_le a1 (max_le a2 a3))

theorem fin_3_1 : (3 : Fin 8) + 1 = 4 := rfl

section main
variable {k : ℕ} {f : ℝ → ℝ} {w lam : Fin k → ℝ} {c : ℝ}
  (hf : ∀ t : ℝ, t < 1 → f t = c + ∑ j, w j * expPot (lam j) t)

include hf in
/-- 固定 `δ` 的主步骤。 -/
theorem half_step {m ρ ε K Ku ru Kψ rψ r1 C δ : ℝ} {X : Points 8}
    (hnear : ∀ W, dist W optEight < ρ → NearO f m W) (hε : 0 < ε)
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
    (hlu : ∀ M a : ℝ, |M - codeQ| < ru → |a - Real.sqrt codeQ| < ru →
      |parU (M, a)| ≤ Ku * max |M - codeQ| |a - Real.sqrt codeQ|)
    (hlψ : ∀ z : P5, dist z z0 < rψ → |parPsi z| ≤ Kψ * dist z z0)
    (hKu : 0 ≤ Ku) (hKψ : 0 ≤ Kψ)
    (hX1 : ∀ X' : Points 8, dist X' optEight < r1 →
      (∀ M, codeQ ≤ M → M < 1 → capMin f M X' → ∀ i, ⟪X' i, X' (i + 2)⟫ = M) ∧
      (sv X' ≠ 0 ∧ dv X' ≠ 0 ∧ 0 < ⟪X' 2, cross (f3v X') (f1v X')⟫) ∧
      dist (nrm X') optEight < ρ / 2)
    (hC : 0 < C) (hδ : 0 < δ) (d1 : C * δ < r1) (d2 : C * δ < 1 / 10) (d3 : δ < 1 / 100)
    (d4 : 13 * C * δ < ρ / 4) (d5a : δ < ru) (d5b : C * δ < ru)
    (d6 : (1 + 15 * C) * δ < rψ) (d7a : δ < ε / 2)
    (d7b : (2 * Ku * (1 + C) + Kψ * (1 + 15 * C)) * δ < ε / 2)
    (d8 : 169 * C ^ 2 * δ < 2)
    (d9 : K * (2 * Ku * (1 + C) + Kψ * (1 + 15 * C)) ^ 2 * δ < 1)
    (d10 : K * (2 * Ku * (1 + C) + Kψ * (1 + 15 * C)) ^ 2 * δ < m)
    (hcap : capMin f (codeQ + δ) X) (hXO : ∀ i, ‖optEight i - X i‖ ≤ C * δ) :
    ∃ u v ψ : ℝ, |u| + |v| + |ψ| ≤ (2 * Ku * (1 + C) + Kψ * (1 + 15 * C)) * δ ∧
      shape X = shape (inHalf (codeQ + δ) u v ψ) := by
  have hq := q_bounds
  have hM0 : 0 < codeQ + δ := by linarith
  have hM1 : codeQ + δ < 0.3 := by linarith
  have hMlo : codeQ ≤ codeQ + δ := by linarith
  have hMhi : codeQ + δ < 1 := by linarith
  have hMq : |codeQ + δ - codeQ| = δ := by rw [add_sub_cancel_left, abs_of_pos hδ]
  have hKp0 : 0 ≤ 2 * Ku * (1 + C) + Kψ * (1 + 15 * C) := by positivity
  have hA2 : (2 : ℝ) ≤ 2 + Real.sqrt 2 / 2 := by have := Real.sqrt_nonneg 2; linarith
  have hXn : ∀ j, ‖X j‖ = 1 := hcap.1.2
  have hinj : Function.Injective X := hcap.1.1
  have hCδ : 0 ≤ C * δ := by positivity
  have hdist : dist X optEight < r1 :=
    lt_of_le_of_lt (dist_le_of_pts hCδ (fun j => by rw [norm_sub_rev]; exact hXO j)) d1
  obtain ⟨hEqA, ⟨hs, hd, hy⟩, hPO⟩ := hX1 X hdist
  have hA : ∀ i, ⟪X i, X (i + 2)⟫ = codeQ + δ := hEqA _ hMlo hMhi hcap
  have hcapP : capMin f (codeQ + δ) (nrm X) := capMin_shape hcap (shape_nrm hXn hs hd).symm
  have hPn : ∀ j, ‖nrm X j‖ = 1 := nrm_norm hXn hs hd
  obtain ⟨ha0, ha_close, hb0, hb_close, hS, hφ0, hφr⟩ := tilt_base hXn hs hd hXO d2
  have hφρ : phi (nrm X) < ρ / 4 := lt_of_le_of_lt hφr (by linarith)
  obtain ⟨hNY, hZ⟩ := tilt_near hPn hφ0 hPO hφρ hnear
  obtain ⟨ha41, -, hasq⟩ := close_facts ha_close d2
  obtain ⟨hb41, hb62, hbsq⟩ := close_facts hb_close d2
  have hbl : ‖oddSum (nrm X)‖ / 2 < 1 := by linarith
  obtain ⟨hring, hcs, hc0, hs0⟩ := tilt_ring hXn hinj hA hs hd hy hS hbl hNY
  obtain ⟨hEn, hCe⟩ := tilt_energy hf hPn hcapP.2.1 hφ0 hring hZ
  obtain ⟨g01, g12⟩ := tilt_inner hXn hs hd hXO hφ0
  have hMa := div_sq_lt_one hM0 hM1 ha41
  have hMb := div_sq_lt_one hM0 hM1 hb41
  -- 两条跨环内积的 `Qp` 形式与参数读出
  obtain ⟨i01, i12⟩ := ring8_inner01 hasq.le hbsq.le hMa.le hMb.le hcs
  rw [← hring] at i01 i12
  obtain ⟨hcos, hsin⟩ := cos_sin_of (M := codeQ + δ)
    (c := tilt (nrm X) (phi (nrm X)) 1 0 / R (‖oddSum (nrm X)‖ / 2))
    (s := tilt (nrm X) (phi (nrm X)) 1 1 / R (‖oddSum (nrm X)‖ / 2)) hasq hbsq hMa
  rw [← i01, ← i12] at hcos hsin
  have h15 : 2 * (C * δ) + phi (nrm X) ≤ 15 * C * δ := by linarith
  have hbound := params_bound hlu hlψ hKu hKψ hC hδ rfl d5a d5b d6 ha_close hb_close
    (g01.trans h15) (g12.trans h15) hcos hsin
  have hYin := hring.trans (ring8_inHalf hM0 ha0 hb0 hcs (by linarith))
  -- 参数点
  have hp := mem_ball_param hMq d7a.le (hbound.trans d7b.le)
  have hGp := hgood _ (lt_of_le_of_lt hp (by linarith))
  obtain ⟨q1, q2, q3, q4⟩ := C_of_good hGp
  simp only at q1 q2 q3 q4
  rw [← hYin] at q1 q2 q3 q4
  have hFp : F f (codeQ + δ, parU (codeQ + δ, ‖sv X‖ / 2),
      parU (codeQ + δ, ‖oddSum (nrm X)‖ / 2),
      Real.arctan ((tilt (nrm X) (phi (nrm X)) 1 1 / R (‖oddSum (nrm X)‖ / 2) -
        tilt (nrm X) (phi (nrm X)) 1 0 / R (‖oddSum (nrm X)‖ / 2)) /
        (tilt (nrm X) (phi (nrm X)) 1 1 / R (‖oddSum (nrm X)‖ / 2) +
        tilt (nrm X) (phi (nrm X)) 1 0 / R (‖oddSum (nrm X)‖ / 2)))) =
      Energy (dot f) (tilt (nrm X) (phi (nrm X))) := by
    show Energy (dot f) (inHalf _ _ _ _) = _
    rw [← hYin]
  have hw := (norm_dirW_le (codeQ + δ) _ _ _).trans hbound
  obtain ⟨hw1, hwm⟩ := w_bounds hK0 (norm_nonneg _) hw hδ d9 d10 hA2
  have hs1 := phi_sq_le hφ0 hφr hδ d8 hA2
  have e3' := hCe 3
  rw [fin_3_1] at e3'
  have hzero := no_tilt hε hgood hF hC1 hC2 hC3 hC4 hK0 hKF hK1 hK2 hK3 hK4 hδ rfl rfl
    hp hcapP hφ0 (by rw [hFp]; exact hEn) (by rw [q1]; exact hCe 0) (by rw [q4]; exact e3')
    (by rw [q2]; exact hCe 1) (by rw [q3]; exact hCe 2) hs1 hw1 hwm
  have hYP : tilt (nrm X) (phi (nrm X)) = nrm X := by rw [hzero, tilt_zero]
  exact ⟨_, _, _, hbound,
    (shape_nrm hXn hs hd).symm.trans (congrArg shape (hYP.symm.trans hYin))⟩

end main

section half
variable {k : ℕ} {f : ℝ → ℝ} {w lam : Fin k → ℝ} {c : ℝ}
  (hM535 : M535) (hM519 : M519)
  (hf : ∀ t : ℝ, t < 1 → f t = c + ∑ j, w j * expPot (lam j) t)
  (hpos : ∀ j, 0 < w j ∧ 0 < lam j) (hk0 : 0 < k)
include hM535 hM519 hf hpos hk0

/-- 离编码 `Cδ` 以内的约束极小者是 `inHalf`。 -/
theorem half (C : ℝ) (hC : 0 < C) : ∃ C2 : ℝ, 0 < C2 ∧ ∀ᶠ δ in 𝓝[>] (0 : ℝ),
    ∀ X : Points 8, capMin f (codeQ + δ) X → (∀ i, ‖optEight i - X i‖ ≤ C * δ) →
      ∃ u v ψ : ℝ, |u| + |v| + |ψ| ≤ C2 * δ ∧ shape X = shape (inHalf (codeQ + δ) u v ψ) := by
  obtain ⟨m, hm, ρ, hρ, hnear⟩ := near_ball hM535 hM519 hf hpos hk0
  obtain ⟨ε, hε, hgood, hF⟩ := F_ball (smooth_f hf)
  obtain ⟨hC1, hC2, hC3, hC4⟩ := cd_C_ball hgood
  obtain ⟨KF, hKF0, hKF⟩ := D2_bound hε hF
  obtain ⟨K1, hK10, hK1⟩ := D2_bound hε hC1
  obtain ⟨K2, hK20, hK2⟩ := D2_bound hε hC2
  obtain ⟨K3, hK30, hK3⟩ := D2_bound hε hC3
  obtain ⟨K4, hK40, hK4⟩ := D2_bound hε hC4
  set K := KF + K1 + K2 + K3 + K4 with hK
  have hK0 : 0 ≤ K := by positivity
  obtain ⟨Ku, hKu, ru, hru, hlu⟩ := lip_parU
  obtain ⟨Kψ, hKψ, rψ, hrψ, hlψ⟩ := lip_parPsi
  have hev : ∀ᶠ X in 𝓝 optEight,
      (∀ M, codeQ ≤ M → M < 1 → capMin f M X → ∀ i, ⟪X i, X (i + 2)⟫ = M) ∧
      (sv X ≠ 0 ∧ dv X ≠ 0 ∧ 0 < ⟪X 2, cross (f3v X) (f1v X)⟫) ∧
      dist (nrm X) optEight < ρ / 2 := by
    filter_upwards [eq_A hM535 hM519 hf hpos hk0, near_frame,
      nrm_tendsto (Metric.ball_mem_nhds optEight (by linarith : (0 : ℝ) < ρ / 2))]
      with X h1 h2 h3
    exact ⟨h1, h2, h3⟩
  obtain ⟨r1, hr1, hX1⟩ := Metric.eventually_nhds_iff.mp hev
  set Kp := 2 * Ku * (1 + C) + Kψ * (1 + 15 * C) with hKp
  have hKp0 : 0 ≤ Kp := by positivity
  refine ⟨Kp + 1, by positivity, ?_⟩
  filter_upwards [self_mem_nhdsWithin, ev_mul_lt C hr1,
    ev_mul_lt C (by norm_num : (0 : ℝ) < 1 / 10), ev_mul_lt 1 (by norm_num : (0 : ℝ) < 1 / 100),
    ev_mul_lt (13 * C) (by linarith : 0 < ρ / 4), ev_mul_lt 1 hru, ev_mul_lt C hru,
    ev_mul_lt (1 + 15 * C) hrψ, ev_mul_lt 1 (by linarith : 0 < ε / 2),
    ev_mul_lt Kp (by linarith : 0 < ε / 2), ev_mul_lt (169 * C ^ 2) (by norm_num : (0 : ℝ) < 2),
    ev_mul_lt (K * Kp ^ 2) one_pos, ev_mul_lt (K * Kp ^ 2) hm]
    with δ hδ d1 d2 d3 d4 d5a d5b d6 d7a d7b d8 d9 d10
  intro X hcap hXO
  have hδ' : 0 < δ := hδ
  obtain ⟨u, v, ψ, hb, hsh⟩ := half_step hf hnear hε hgood hF hC1 hC2 hC3 hC4 hK0
    (fun y hy => (hKF y hy).trans (by linarith)) (fun y hy => (hK1 y hy).trans (by linarith))
    (fun y hy => (hK2 y hy).trans (by linarith)) (fun y hy => (hK3 y hy).trans (by linarith))
    (fun y hy => (hK4 y hy).trans (by linarith)) hlu hlψ hKu hKψ hX1 hC hδ' d1 d2
    (by linarith) d4 (by linarith) d5b d6 (by linarith) d7b d8 d9 d10 hcap hXO
  have hle : (2 * Ku * (1 + C) + Kψ * (1 + 15 * C)) * δ ≤ (Kp + 1) * δ :=
    mul_le_mul_of_nonneg_right (by linarith) hδ'.le
  exact ⟨u, v, ψ, hb.trans hle, hsh⟩

end half

/-- M537。 -/
theorem m537 (hM519 : M519) (hM534 : M534) (hM535 : M535) : M537 := by
  intro k f hspec
  obtain ⟨hk0, w, lam, c, hpos, hf⟩ := hspec
  obtain ⟨C, hC, hloc⟩ := localize hM519 hM534
  obtain ⟨C2, hC2, hhalf⟩ := half hM535 hM519 hf hpos hk0 C hC
  refine ⟨C2, hC2, ?_⟩
  filter_upwards [hloc, hhalf] with δ hl hh
  intro X hcap
  obtain ⟨Q, σ, hQ⟩ := hl X hcap.1 hcap.2.1
  have hsh : shape (fun i => Q (X (σ i))) = shape X := shape_of_pts Q σ (fun i => rfl)
  have hcap' : capMin f (codeQ + δ) (fun i => Q (X (σ i))) := capMin_shape hcap hsh.symm
  obtain ⟨u, v, ψ, hb, hs⟩ := hh _ hcap' hQ
  exact ⟨u, v, ψ, hb, hsh.symm.trans hs⟩

end Sphere.Work.M537
