import SphereWork.M805.Ref

/-!
# M805：四固定点镜面情形的实数部分

镜面法向为 `u`。两对交换点的高度为 `±ta`、`±tb`（`ta, tb > 0`），水平部分长度为
`ra`、`rb`（`rb ≤ ra`）。以 `a` 的水平方向为第一轴，`b` 的水平部分为 `(P, R)`，`R ≥ 0`；
四个固定点落在镜面的单位圆上，坐标 `(x k, y k)`。记 `q = jointQ`、`α = arccos q`。

* 每个闭半圆至多含两个固定点：三点需要 `arccos qq + 2α ≤ π`，与常数不符；
* `βa = arccos (q/ra)`、`βb = arccos (q/rb)` 为两个排除弧的半宽，`b` 的方位角 `ψ > π/2`，
  上下各两个固定点给出 `βa + βb ≤ π - α`；
* 这化为 `(ra² - q²)(rb² - q²) ≤ (q² + q ra rb)²`；与 `ta tb - ra rb ≤ q`、
  `ra² ≤ (1 + q)/2` 合并只能 `ra² = (1 + q)/2`、`rb² = 4q - 1`、`ra rb = q`；
* 于是 `P = -ww`、`R = 0`，固定点被夹在两段长为 `α` 的弧的端点上。
-/

noncomputable section

namespace Sphere.Work.M805
open Sphere Sphere.Tasks Real

/-! ## 常数 -/

theorem jq_pos : 0 < jointQ := by linarith [jq_bounds.1]

theorem alpha_pos : 0 < arccos jointQ := arccos_pos.mpr (by linarith [jq_bounds.2])

theorem cos_alpha : cos (arccos jointQ) = jointQ :=
  cos_arccos (by linarith [jq_bounds.1]) (by linarith [jq_bounds.2])

theorem qq_lt_one : qq < 1 := by
  have h : qq ^ 2 < 1 ^ 2 := by rw [qq_sq]; linarith [jq_bounds.2]
  exact lt_of_pow_lt_pow_left₀ 2 zero_le_one h

theorem ww_lt_one : ww < 1 := by
  have h : ww ^ 2 < 1 ^ 2 := by rw [ww_sq_lin]; linarith [jq_bounds.2]
  exact lt_of_pow_lt_pow_left₀ 2 zero_le_one h

theorem jq_lt_ww : jointQ < ww := by
  have h : jointQ ^ 2 < ww ^ 2 := by rw [ww_sq_lin]; nlinarith [jq_quad, jq_bounds.1]
  exact lt_of_pow_lt_pow_left₀ 2 ww_pos.le h

theorem ww_le_qq : ww ≤ qq := by
  have h : ww ^ 2 ≤ qq ^ 2 := by rw [ww_sq_lin, qq_sq]; linarith [jq_bounds.2]
  exact le_of_pow_le_pow_left₀ two_ne_zero qq_pos.le h

theorem qq_lt : qq < 3 * jointQ := by
  have h : qq ^ 2 < (3 * jointQ) ^ 2 := by rw [qq_sq]; nlinarith [jq_quad, jq_bounds.2]
  exact lt_of_pow_lt_pow_left₀ 2 (by linarith [jq_bounds.1]) h

/-- 三个点放不进以 `arccos qq` 为起点的半圆。 -/
theorem angle_two : π < arccos qq + 2 * arccos jointQ := by
  by_contra h
  push Not at h
  have h1 : cos (π - 2 * arccos jointQ) ≤ cos (arccos qq) :=
    cos_le_cos_of_nonneg_of_le_pi (arccos_nonneg qq) (by linarith [alpha_pos]) (by linarith)
  rw [cos_pi_sub, cos_two_mul, cos_alpha, cos_arccos (by linarith [qq_pos]) qq_lt_one.le] at h1
  linarith [qq_lt, jq_quad]

theorem angle_one : π / 2 < arccos qq + arccos jointQ := by
  by_contra h
  push Not at h
  have h1 : cos (π / 2 - arccos jointQ) ≤ cos (arccos qq) :=
    cos_le_cos_of_nonneg_of_le_pi (arccos_nonneg qq) (by linarith [alpha_pos, pi_pos])
      (by linarith)
  rw [cos_pi_div_two_sub, sin_arccos, cos_arccos (by linarith [qq_pos]) qq_lt_one.le] at h1
  have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
  rw [Real.sq_sqrt (by nlinarith [jq_bounds.2, jq_bounds.1]), qq_sq] at h2
  linarith [jq_quad, jq_bounds.1]

/-- 两段排除弧在等号时恰好拼成 `π - α`。 -/
theorem angle_eq : arccos qq + arccos ww = π - arccos jointQ := by
  have h1 : arccos qq ≤ π / 2 := arccos_le_pi_div_two.mpr qq_pos.le
  have h2 : arccos ww ≤ π / 2 := arccos_le_pi_div_two.mpr ww_pos.le
  have hpq : 1 - qq ^ 2 = pp ^ 2 := by rw [qq_sq, pp_sq]; ring
  have hrw : 1 - ww ^ 2 = rr ^ 2 := by linarith [rr_ww]
  have hc : cos (arccos qq + arccos ww) = -jointQ := by
    rw [cos_add, cos_arccos (by linarith [qq_pos]) qq_lt_one.le,
      cos_arccos (by linarith [ww_pos]) ww_lt_one.le, sin_arccos, sin_arccos, hpq, hrw,
      Real.sqrt_sq pp_pos.le, Real.sqrt_sq rr_pos.le, qq_ww, pp_rr]
    ring
  rw [← arccos_cos (add_nonneg (arccos_nonneg _) (arccos_nonneg _)) (by linarith), hc,
    arccos_neg]

/-! ## 单位圆上的角 -/

theorem le_abs_cases {a b : ℝ} (h : a ≤ |b|) : a ≤ b ∨ a ≤ -b := by
  rcases le_total 0 b with hb | hb
  · left; rwa [abs_of_nonneg hb] at h
  · right; rwa [abs_of_nonpos hb] at h

theorem arccos_le_of_cos_le {d c : ℝ} (h0 : 0 ≤ d) (h1 : d ≤ π) (h : cos d ≤ c) :
    arccos c ≤ d :=
  (arccos_le_arccos h).trans (arccos_cos h0 h1).le

theorem unit_cos {x y : ℝ} (hn : x ^ 2 + y ^ 2 = 1) : cos (arccos x) = x :=
  cos_arccos (by nlinarith [sq_nonneg y]) (by nlinarith [sq_nonneg y])

theorem unit_sin {x y : ℝ} (hn : x ^ 2 + y ^ 2 = 1) (hy : 0 ≤ y) : sin (arccos x) = y := by
  rw [sin_arccos, show 1 - x ^ 2 = y ^ 2 by linarith, Real.sqrt_sq hy]

/-- 上半圆两点：内积不超过 `c` 时角距至少 `arccos c`。 -/
theorem up_up {x1 y1 x2 y2 c : ℝ} (n1 : x1 ^ 2 + y1 ^ 2 = 1) (n2 : x2 ^ 2 + y2 ^ 2 = 1)
    (h1 : 0 ≤ y1) (h2 : 0 ≤ y2) (h : x1 * x2 + y1 * y2 ≤ c) :
    arccos c ≤ |arccos x1 - arccos x2| := by
  apply arccos_le_of_cos_le (abs_nonneg _)
  · rw [abs_le]
    constructor <;>
      linarith [arccos_nonneg x1, arccos_le_pi x1, arccos_nonneg x2, arccos_le_pi x2]
  · rw [cos_abs, cos_sub, unit_cos n1, unit_cos n2, unit_sin n1 h1, unit_sin n2 h2]
    exact h

/-- 上半圆一点与下半圆一点：两角之和不超过 `2π - arccos c`。 -/
theorem up_dn {x1 y1 x2 y2 c : ℝ} (n1 : x1 ^ 2 + y1 ^ 2 = 1) (n2 : x2 ^ 2 + y2 ^ 2 = 1)
    (h1 : 0 ≤ y1) (h2 : y2 ≤ 0) (h : x1 * x2 + y1 * y2 ≤ c) :
    arccos x1 + arccos x2 ≤ 2 * π - arccos c := by
  have a1 := arccos_nonneg x1
  have a2 := arccos_nonneg x2
  have b1 := arccos_le_pi x1
  have b2 := arccos_le_pi x2
  have bc := arccos_le_pi c
  by_cases hs : arccos x1 + arccos x2 ≤ π
  · linarith
  · push Not at hs
    have n2' : x2 ^ 2 + (-y2) ^ 2 = 1 := by linarith
    have key : arccos c ≤ 2 * π - (arccos x1 + arccos x2) := by
      apply arccos_le_of_cos_le (by linarith) (by linarith)
      rw [cos_two_pi_sub, cos_add, unit_cos n1, unit_cos n2, unit_sin n1 h1,
        unit_sin n2' (by linarith)]
      linarith
    linarith

/-! ## 每个闭半圆至多两个固定点 -/

theorem no_three_up {x y : Fin 4 → ℝ} (hn : ∀ k, x k ^ 2 + y k ^ 2 = 1)
    (hx : ∀ k, x k ≤ qq) (hf : ∀ k l, k ≠ l → x k * x l + y k * y l ≤ jointQ)
    {i j k : Fin 4} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hi : 0 ≤ y i) (hj : 0 ≤ y j) (hk : 0 ≤ y k) : False := by
  have a1 := up_up (hn i) (hn j) hi hj (hf i j hij)
  have a2 := up_up (hn i) (hn k) hi hk (hf i k hik)
  have a3 := up_up (hn j) (hn k) hj hk (hf j k hjk)
  have b1 := arccos_le_arccos (hx i)
  have b2 := arccos_le_arccos (hx j)
  have b3 := arccos_le_arccos (hx k)
  have c1 := arccos_le_pi (x i)
  have c2 := arccos_le_pi (x j)
  have c3 := arccos_le_pi (x k)
  have h2 := angle_two
  have h0 := alpha_pos
  rcases le_abs_cases a1 with e1 | e1 <;> rcases le_abs_cases a2 with e2 | e2 <;>
    rcases le_abs_cases a3 with e3 | e3 <;> linarith

theorem no_three_dn {x y : Fin 4 → ℝ} (hn : ∀ k, x k ^ 2 + y k ^ 2 = 1)
    (hx : ∀ k, x k ≤ qq) (hf : ∀ k l, k ≠ l → x k * x l + y k * y l ≤ jointQ)
    {i j k : Fin 4} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hi : y i ≤ 0) (hj : y j ≤ 0) (hk : y k ≤ 0) : False :=
  no_three_up (y := fun k => -y k) (fun k => by linarith [hn k]) hx
    (fun k l hkl => by linarith [hf k l hkl]) hij hik hjk (by linarith) (by linarith)
    (by linarith)

/-- 四个固定点上下各两个。 -/
theorem split22 {x y : Fin 4 → ℝ} (hn : ∀ k, x k ^ 2 + y k ^ 2 = 1)
    (hx : ∀ k, x k ≤ qq) (hf : ∀ k l, k ≠ l → x k * x l + y k * y l ≤ jointQ) :
    ∃ U1 U2 D1 D2 : Fin 4, U1 ≠ U2 ∧ U1 ≠ D1 ∧ U1 ≠ D2 ∧ U2 ≠ D1 ∧ U2 ≠ D2 ∧ D1 ≠ D2 ∧
      0 ≤ y U1 ∧ 0 ≤ y U2 ∧ y D1 ≤ 0 ∧ y D2 ≤ 0 := by
  have d01 : (0 : Fin 4) ≠ 1 := by decide
  have d02 : (0 : Fin 4) ≠ 2 := by decide
  have d03 : (0 : Fin 4) ≠ 3 := by decide
  have d12 : (1 : Fin 4) ≠ 2 := by decide
  have d13 : (1 : Fin 4) ≠ 3 := by decide
  have d23 : (2 : Fin 4) ≠ 3 := by decide
  have up := fun {i j k : Fin 4} => @no_three_up x y hn hx hf i j k
  have dn := fun {i j k : Fin 4} => @no_three_dn x y hn hx hf i j k
  rcases le_or_gt 0 (y 0) with h0 | h0 <;> rcases le_or_gt 0 (y 1) with h1 | h1 <;>
    rcases le_or_gt 0 (y 2) with h2 | h2 <;> rcases le_or_gt 0 (y 3) with h3 | h3
  all_goals first
    | exact (up d01 d02 d12 h0 h1 h2).elim
    | exact (up d01 d03 d13 h0 h1 h3).elim
    | exact (up d02 d03 d23 h0 h2 h3).elim
    | exact (up d12 d13 d23 h1 h2 h3).elim
    | exact (dn d01 d02 d12 h0.le h1.le h2.le).elim
    | exact (dn d01 d03 d13 h0.le h1.le h3.le).elim
    | exact (dn d02 d03 d23 h0.le h2.le h3.le).elim
    | exact (dn d12 d13 d23 h1.le h2.le h3.le).elim
    | exact ⟨0, 1, 2, 3, d01, d02, d03, d12, d13, d23, h0, h1, h2.le, h3.le⟩
    | exact ⟨0, 2, 1, 3, d02, d01, d03, d12.symm, d23, d13, h0, h2, h1.le, h3.le⟩
    | exact ⟨0, 3, 1, 2, d03, d01, d02, d13.symm, d23.symm, d12, h0, h3, h1.le, h2.le⟩
    | exact ⟨1, 2, 0, 3, d12, d01.symm, d13, d02.symm, d23, d03, h1, h2, h0.le, h3.le⟩
    | exact ⟨1, 3, 0, 2, d13, d01.symm, d12, d03.symm, d23.symm, d02, h1, h3, h0.le, h2.le⟩
    | exact ⟨2, 3, 0, 1, d23, d02.symm, d12.symm, d03.symm, d13.symm, d01, h2, h3, h0.le,
        h1.le⟩

/-! ## 角度不等式 -/

/-- 上下各两个固定点、两段排除弧与 `b` 的方位角：两排除弧半宽之和不超过 `π - α`。 -/
theorem angle_sum {α βa βb ψ θ1 θ2 φ1 φ2 : ℝ}
    (hθ1 : βa ≤ θ1) (hθ2 : βa ≤ θ2) (hφ1 : βa ≤ φ1) (hφ2 : βa ≤ φ2)
    (hθ1π : θ1 ≤ π) (hθ2π : θ2 ≤ π) (hψπ : ψ ≤ π)
    (hψ : π / 2 < ψ) (hb : π / 2 < βb + α)
    (h12 : α ≤ |θ1 - θ2|) (hφ12 : α ≤ |φ1 - φ2|)
    (hψ1 : βb ≤ |θ1 - ψ|) (hψ2 : βb ≤ |θ2 - ψ|)
    (s11 : θ1 + φ1 ≤ 2 * π - α) (s12 : θ1 + φ2 ≤ 2 * π - α)
    (s21 : θ2 + φ1 ≤ 2 * π - α) (s22 : θ2 + φ2 ≤ 2 * π - α) :
    βa + βb ≤ π - α := by
  rcases le_abs_cases h12 with h | h <;> rcases le_abs_cases hφ12 with h' | h' <;>
    rcases le_abs_cases hψ1 with k1 | k1 <;> rcases le_abs_cases hψ2 with k2 | k2 <;>
    linarith

/-! ## 多项式部分 -/

/-- 角度不等式的多项式形式与 `b` 的约束同时成立时，两个水平长度取等号值。 -/
theorem conc_alg {m ra rb : ℝ} (hq : 2 * m ^ 2 + 3 * m - 1 = 0) (hm0 : 1 / 5 < m)
    (hm1 : m < 1 / 3) (hra : 0 < ra) (hrb : 0 < rb) (hab : rb ≤ ra)
    (haL : ra ^ 2 ≤ (1 + m) / 2)
    (hC : 1 - m ^ 2 ≤ ra ^ 2 + rb ^ 2 + 2 * m * (ra * rb))
    (hE : (ra ^ 2 - m ^ 2) * (rb ^ 2 - m ^ 2) ≤ (m ^ 2 + m * (ra * rb)) ^ 2) :
    ra ^ 2 = (1 + m) / 2 ∧ rb ^ 2 = 4 * m - 1 ∧ ra * rb = m := by
  have hba : rb ^ 2 ≤ ra ^ 2 := pow_le_pow_left₀ hrb.le hab 2
  have hbL : rb ^ 2 ≤ (1 + m) / 2 := le_trans hba haL
  have hs2 : (ra * rb) ^ 2 = ra ^ 2 * rb ^ 2 := by ring
  have hs0 : 0 < ra * rb := mul_pos hra hrb
  generalize ra * rb = s at hC hE hs2 hs0 ⊢
  generalize ra ^ 2 = A at haL hC hE hs2 hba ⊢
  generalize rb ^ 2 = B at hbL hC hE hs2 hba ⊢
  have hD : 0 ≤ ((1 + m) / 2 - A) * ((1 + m) / 2 - B) :=
    mul_nonneg (by linarith) (by linarith)
  have hL0 : (0 : ℝ) ≤ (1 + m) / 2 := by linarith
  have hC' : 0 ≤ (1 + m) / 2 * (A + B + 2 * m * s) - (1 + m) / 2 * (1 - m ^ 2) := by
    have := mul_le_mul_of_nonneg_left hC hL0
    linarith
  -- 第一步：`s ≥ m`
  have I1 : (s - m) * (s + m * (2 + m)) = ((1 + m) / 2 - A) * ((1 + m) / 2 - B) +
      ((1 + m) / 2 * (A + B + 2 * m * s) - (1 + m) / 2 * (1 - m ^ 2)) + (s ^ 2 - A * B) := by
    linear_combination (-(3 * m + 1) / 4) * hq
  have hsm : m ≤ s := by
    by_contra h
    push Not at h
    have h1 : (s - m) * (s + m * (2 + m)) < 0 :=
      mul_neg_of_neg_of_pos (by linarith) (by nlinarith)
    have h2 : s ^ 2 - A * B = 0 := by rw [hs2]; ring
    linarith
  -- 第二步：`s = m` 且 `((1 + m)/2 - A)((1 + m)/2 - B) = 0`
  have I2 : (s - m) * ((1 + 11 * m) * (s + m) / 8 - (5 - 17 * m) / 8) +
      m ^ 2 * (((1 + m) / 2 - A) * ((1 + m) / 2 - B)) =
      -((1 + m) / 2 * ((m ^ 2 + m * s) ^ 2 - (A - m ^ 2) * (B - m ^ 2))) +
      ((1 + m) / 2 - m ^ 2) * (s ^ 2 - A * B) := by
    linear_combination
      ((4 * m ^ 2 * s + m ^ 2 + 2 * m * s ^ 2 - 2 * m * s - 5 * m + 3 * s ^ 2 + 5 * s) / 8) * hq
  have hF : 0 < (1 + 11 * m) * (s + m) / 8 - (5 - 17 * m) / 8 := by nlinarith
  have hE' : 0 ≤ (1 + m) / 2 * ((m ^ 2 + m * s) ^ 2 - (A - m ^ 2) * (B - m ^ 2)) :=
    mul_nonneg hL0 (by linarith)
  have hAB : s ^ 2 - A * B = 0 := by rw [hs2]; ring
  have hm2D : 0 ≤ m ^ 2 * (((1 + m) / 2 - A) * ((1 + m) / 2 - B)) :=
    mul_nonneg (sq_nonneg m) hD
  have hprod : 0 ≤ (s - m) * ((1 + 11 * m) * (s + m) / 8 - (5 - 17 * m) / 8) :=
    mul_nonneg (by linarith) hF.le
  have hzero : (s - m) * ((1 + 11 * m) * (s + m) / 8 - (5 - 17 * m) / 8) = 0 := by
    rw [hAB, mul_zero, add_zero] at I2
    linarith
  have hseq : s = m := by
    rcases mul_eq_zero.mp hzero with h | h
    · linarith
    · linarith
  have hD0 : ((1 + m) / 2 - A) * ((1 + m) / 2 - B) = 0 := by
    have : m ^ 2 * (((1 + m) / 2 - A) * ((1 + m) / 2 - B)) = 0 := by
      rw [hAB, mul_zero, add_zero] at I2
      linarith
    rcases mul_eq_zero.mp this with h | h
    · exfalso; have : m = 0 := pow_eq_zero_iff (two_ne_zero) |>.mp h
      linarith
    · exact h
  have hAeq : A = (1 + m) / 2 := by
    rcases mul_eq_zero.mp hD0 with h | h
    · linarith
    · -- `B = (1 + m)/2` 迫使 `A = (1 + m)/2`，于是 `s² = ((1 + m)/2)²`，与 `s = m` 矛盾
      exfalso
      have hA : A = (1 + m) / 2 := by linarith
      have hB : B = (1 + m) / 2 := by linarith
      have e : s ^ 2 = A * B := hs2
      rw [hseq, hA, hB] at e
      nlinarith [mul_pos (show 0 < (1 + m) / 2 - m by linarith)
        (show 0 < (1 + m) / 2 + m by linarith)]
  refine ⟨hAeq, ?_, hseq⟩
  have hLB : (1 + m) / 2 * B = (1 + m) / 2 * (4 * m - 1) := by
    have : A * B = m ^ 2 := by rw [← hs2, hseq]
    rw [hAeq] at this
    linear_combination this - (1 / 2) * hq
  exact mul_left_cancel₀ (by linarith) hLB

/-! ## 固定点的位置 -/

/-- 同在上半圆、横坐标夹在 `[-qq, ww]` 中且内积不超过 `q` 的两点只能是两段弧的端点。 -/
theorem pin_up {x1 y1 x2 y2 : ℝ} (n1 : x1 ^ 2 + y1 ^ 2 = 1) (n2 : x2 ^ 2 + y2 ^ 2 = 1)
    (h1 : 0 ≤ y1) (h2 : 0 ≤ y2) (a1 : x1 ≤ ww) (a2 : x2 ≤ ww) (b1 : -qq ≤ x1)
    (b2 : -qq ≤ x2) (h : x1 * x2 + y1 * y2 ≤ jointQ) :
    (x1 = ww ∧ y1 = rr ∧ x2 = -qq ∧ y2 = pp) ∨ (x1 = -qq ∧ y1 = pp ∧ x2 = ww ∧ y2 = rr) := by
  have hα := up_up n1 n2 h1 h2 h
  have l1 := arccos_le_arccos a1
  have l2 := arccos_le_arccos a2
  have u1 := arccos_le_arccos b1
  have u2 := arccos_le_arccos b2
  have he := angle_eq
  rw [arccos_neg] at u1 u2
  have nw : ww ^ 2 + rr ^ 2 = 1 := by linarith [rr_ww]
  have nq : (-qq) ^ 2 + pp ^ 2 = 1 := by rw [neg_sq, qq_sq, pp_sq]; ring
  have cw : cos (arccos ww) = ww := unit_cos nw
  have sw : sin (arccos ww) = rr := unit_sin nw rr_pos.le
  have cq : cos (arccos (-qq)) = -qq := unit_cos nq
  have sq' : sin (arccos (-qq)) = pp := unit_sin nq pp_pos.le
  rw [arccos_neg] at cq sq'
  rcases le_abs_cases hα with k | k
  · have e1 : arccos x1 = π - arccos qq := by linarith
    have e2 : arccos x2 = arccos ww := by linarith
    right
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [← unit_cos n1, e1, cq]
    · rw [← unit_sin n1 h1, e1, sq']
    · rw [← unit_cos n2, e2, cw]
    · rw [← unit_sin n2 h2, e2, sw]
  · have e1 : arccos x1 = arccos ww := by linarith
    have e2 : arccos x2 = π - arccos qq := by linarith
    left
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [← unit_cos n1, e1, cw]
    · rw [← unit_sin n1 h1, e1, sw]
    · rw [← unit_cos n2, e2, cq]
    · rw [← unit_sin n2 h2, e2, sq']

theorem pin_dn {x1 y1 x2 y2 : ℝ} (n1 : x1 ^ 2 + y1 ^ 2 = 1) (n2 : x2 ^ 2 + y2 ^ 2 = 1)
    (h1 : y1 ≤ 0) (h2 : y2 ≤ 0) (a1 : x1 ≤ ww) (a2 : x2 ≤ ww) (b1 : -qq ≤ x1)
    (b2 : -qq ≤ x2) (h : x1 * x2 + y1 * y2 ≤ jointQ) :
    (x1 = ww ∧ y1 = -rr ∧ x2 = -qq ∧ y2 = -pp) ∨
      (x1 = -qq ∧ y1 = -pp ∧ x2 = ww ∧ y2 = -rr) := by
  rcases pin_up (y1 := -y1) (y2 := -y2) (by linarith) (by linarith) (by linarith) (by linarith)
    a1 a2 b1 b2 (by linarith) with ⟨c1, c2, c3, c4⟩ | ⟨c1, c2, c3, c4⟩
  · left; exact ⟨c1, by linarith, c3, by linarith⟩
  · right; exact ⟨c1, by linarith, c3, by linarith⟩

/-! ## 合并 -/

/-- 粗界：高度至少 `pp`，`b` 的水平长度 `rb` 夹在 `ww` 与 `ra` 之间，`P < 0`。 -/
theorem mv_bounds {ta ra tb P R rb : ℝ}
    (hta : 0 < ta) (hra : 0 < ra) (htb : 0 < tb)
    (na : ta ^ 2 + ra ^ 2 = 1) (nb : tb ^ 2 + P ^ 2 + R ^ 2 = 1)
    (hab : P ^ 2 + R ^ 2 ≤ ra ^ 2)
    (pa : ra ^ 2 - ta ^ 2 ≤ jointQ)
    (cab : ra * P + ta * tb ≤ jointQ) (hrb0 : 0 ≤ rb) (hrb2 : rb ^ 2 = P ^ 2 + R ^ 2) :
    -rb ≤ P ∧ P < 0 ∧ 0 < rb ∧ rb ≤ ra ∧ ww ≤ rb ∧ ta * tb - ra * rb ≤ jointQ := by
  have hm := jq_bounds
  have hq := jq_quad
  have hpp := pp_sq
  have hta' : pp ≤ ta :=
    le_of_pow_le_pow_left₀ two_ne_zero hta.le (by rw [pp_sq]; linarith)
  have htb' : pp ≤ tb :=
    le_of_pow_le_pow_left₀ two_ne_zero htb.le (by rw [pp_sq]; linarith)
  have hraq : ra ≤ qq :=
    le_of_pow_le_pow_left₀ two_ne_zero qq_pos.le (by rw [qq_sq]; linarith)
  have hPrb : -rb ≤ P := by nlinarith [sq_nonneg R]
  have hpt : pp * pp ≤ ta * tb := mul_le_mul hta' htb' pp_pos.le hta.le
  have hPneg : P < 0 := by
    by_contra h
    push Not at h
    have : 0 ≤ ra * P := mul_nonneg hra.le h
    nlinarith
  have hrbpos : 0 < rb := by
    rcases hrb0.lt_or_eq with h | h
    · exact h
    · exfalso
      have : P ^ 2 + R ^ 2 = 0 := by rw [← hrb2, ← h]; ring
      nlinarith [sq_nonneg R]
  have hrbra : rb ≤ ra := le_of_pow_le_pow_left₀ two_ne_zero hra.le (by linarith)
  have hC0 : ta * tb - ra * rb ≤ jointQ := by
    have := mul_le_mul_of_nonneg_left hPrb hra.le
    linarith
  have hrbw : ww ≤ rb := by
    by_contra h
    push Not at h
    have htr : rr < tb := by
      have h1 : rb ^ 2 < ww ^ 2 := pow_lt_pow_left₀ h hrb0 two_ne_zero
      have h2 : rr ^ 2 < tb ^ 2 := by nlinarith [rr_ww]
      exact lt_of_pow_lt_pow_left₀ 2 htb.le h2
    have k1 : pp * rr < ta * tb := by
      have := mul_lt_mul_of_pos_left htr pp_pos
      have := mul_le_mul_of_nonneg_right hta' htb.le
      linarith
    have k2 : ra * rb ≤ qq * ww := by
      have := mul_le_mul_of_nonneg_right hraq hrb0
      have := mul_le_mul_of_nonneg_left h.le qq_pos.le
      linarith
    rw [pp_rr] at k1
    rw [qq_ww] at k2
    linarith
  exact ⟨hPrb, hPneg, hrbpos, hrbra, hrbw, hC0⟩

/-- 角度部分：两段排除弧半宽之和不超过 `π - α`。 -/
theorem mv_angles {ra rb P R : ℝ} {x y : Fin 4 → ℝ} (hra : 0 < ra) (hrb : 0 < rb)
    (hR : 0 ≤ R) (hrb2 : rb ^ 2 = P ^ 2 + R ^ 2) (hPneg : P < 0) (hrbw : ww ≤ rb)
    (hraw : ww ≤ ra)
    (hn : ∀ k, x k ^ 2 + y k ^ 2 = 1)
    (va : ∀ k, ra * x k ≤ jointQ) (vb : ∀ k, P * x k + R * y k ≤ jointQ)
    (hf : ∀ k l, k ≠ l → x k * x l + y k * y l ≤ jointQ) :
    arccos (jointQ / ra) + arccos (jointQ / rb) ≤ π - arccos jointQ := by
  have hxq : ∀ k, x k ≤ qq := by
    intro k
    by_contra h
    push Not at h
    have h1 : ww * qq < ww * x k := mul_lt_mul_of_pos_left h ww_pos
    have h2 : ww * x k ≤ ra * x k := mul_le_mul_of_nonneg_right hraw (by linarith [qq_pos])
    rw [mul_comm, qq_ww] at h1
    linarith [va k]
  obtain ⟨U1, U2, D1, D2, d12, d11, d12', d21, d22, dd, sU1, sU2, sD1, sD2⟩ :=
    split22 hn hxq hf
  have nb' : (P / rb) ^ 2 + (R / rb) ^ 2 = 1 := by
    rw [div_pow, div_pow, ← add_div, ← hrb2]; exact div_self (by positivity)
  have hRb : 0 ≤ R / rb := div_nonneg hR hrb.le
  have hxa : ∀ k, x k ≤ jointQ / ra := fun k => by rw [le_div_iff₀ hra]; linarith [va k]
  have hθ := fun k => arccos_le_arccos (hxa k)
  have hψk : ∀ k, 0 ≤ y k → arccos (jointQ / rb) ≤ |arccos (x k) - arccos (P / rb)| :=
    fun k hk => up_up (hn k) nb' hk hRb (by
      calc x k * (P / rb) + y k * (R / rb) = (P * x k + R * y k) / rb := by ring
        _ ≤ jointQ / rb := div_le_div_of_nonneg_right (vb k) hrb.le)
  have hψ : π / 2 < arccos (P / rb) := by
    by_contra h
    push Not at h
    have h1 : 0 ≤ P / rb := arccos_le_pi_div_two.mp h
    have h2 : P / rb < 0 := div_neg_of_neg_of_pos hPneg hrb
    linarith
  have hb : π / 2 < arccos (jointQ / rb) + arccos jointQ := by
    have : arccos qq ≤ arccos (jointQ / rb) := arccos_le_arccos (by
      rw [div_le_iff₀ hrb, ← qq_ww]
      exact mul_le_mul_of_nonneg_left hrbw qq_pos.le)
    linarith [angle_one]
  have h12 := up_up (hn U1) (hn U2) sU1 sU2 (hf U1 U2 d12)
  have hφ12 := up_up (x1 := x D1) (y1 := -y D1) (x2 := x D2) (y2 := -y D2) (c := jointQ)
    (by linarith [hn D1]) (by linarith [hn D2]) (by linarith) (by linarith)
    (by linarith [hf D1 D2 dd])
  have s11 := up_dn (hn U1) (hn D1) sU1 sD1 (hf U1 D1 d11)
  have s12 := up_dn (hn U1) (hn D2) sU1 sD2 (hf U1 D2 d12')
  have s21 := up_dn (hn U2) (hn D1) sU2 sD1 (hf U2 D1 d21)
  have s22 := up_dn (hn U2) (hn D2) sU2 sD2 (hf U2 D2 d22)
  exact angle_sum (hθ U1) (hθ U2) (hθ D1) (hθ D2) (arccos_le_pi _) (arccos_le_pi _)
    (arccos_le_pi _) hψ hb h12 hφ12 (hψk U1 sU1) (hψk U2 sU2) s11 s12 s21 s22

/-- 角度不等式的多项式形式。 -/
theorem mv_poly {ra rb : ℝ} (hra : 0 < ra) (hrb : 0 < rb) (hmra : jointQ ≤ ra)
    (hmrb : jointQ ≤ rb)
    (hsum : arccos (jointQ / ra) + arccos (jointQ / rb) ≤ π - arccos jointQ) :
    (ra ^ 2 - jointQ ^ 2) * (rb ^ 2 - jointQ ^ 2) ≤ (jointQ ^ 2 + jointQ * (ra * rb)) ^ 2 := by
  have hca1 : jointQ / ra ≤ 1 := (div_le_one hra).mpr hmra
  have hcb1 : jointQ / rb ≤ 1 := (div_le_one hrb).mpr hmrb
  have hca0 : 0 ≤ jointQ / ra := div_nonneg jq_pos.le hra.le
  have hcb0 : 0 ≤ jointQ / rb := div_nonneg jq_pos.le hrb.le
  have hcos : cos (π - arccos jointQ) ≤ cos (arccos (jointQ / ra) + arccos (jointQ / rb)) :=
    cos_le_cos_of_nonneg_of_le_pi (add_nonneg (arccos_nonneg _) (arccos_nonneg _))
      (by linarith [arccos_nonneg jointQ]) hsum
  rw [cos_pi_sub, cos_alpha, cos_add, cos_arccos (by linarith) hca1,
    cos_arccos (by linarith) hcb1, sin_arccos, sin_arccos] at hcos
  obtain ⟨ca, hca⟩ : ∃ ca, jointQ / ra = ca := ⟨_, rfl⟩
  obtain ⟨cb, hcb⟩ : ∃ cb, jointQ / rb = cb := ⟨_, rfl⟩
  rw [hca, hcb] at hcos
  rw [hca] at hca1 hca0
  rw [hcb] at hcb1 hcb0
  have hca' : ca * ra = jointQ := by rw [← hca]; field_simp
  have hcb' : cb * rb = jointQ := by rw [← hcb]; field_simp
  have hSa := Real.sqrt_nonneg (1 - ca ^ 2)
  have hSb := Real.sqrt_nonneg (1 - cb ^ 2)
  have hSa2 : Real.sqrt (1 - ca ^ 2) ^ 2 = 1 - ca ^ 2 := Real.sq_sqrt (by nlinarith)
  have hSb2 : Real.sqrt (1 - cb ^ 2) ^ 2 = 1 - cb ^ 2 := Real.sq_sqrt (by nlinarith)
  have key : (1 - ca ^ 2) * (1 - cb ^ 2) ≤ (ca * cb + jointQ) ^ 2 := by
    have h1 : Real.sqrt (1 - ca ^ 2) * Real.sqrt (1 - cb ^ 2) ≤ ca * cb + jointQ := by
      linarith
    have h2 := pow_le_pow_left₀ (mul_nonneg hSa hSb) h1 2
    rw [mul_pow, hSa2, hSb2] at h2
    exact h2
  have e1 : ra ^ 2 - jointQ ^ 2 = ra ^ 2 * (1 - ca ^ 2) := by rw [← hca']; ring
  have e2 : rb ^ 2 - jointQ ^ 2 = rb ^ 2 * (1 - cb ^ 2) := by rw [← hcb']; ring
  have e3 : jointQ ^ 2 = (ca * ra) * (cb * rb) := by rw [hca', hcb']; ring
  have e4 : jointQ ^ 2 + jointQ * (ra * rb) = (ra * rb) * (ca * cb + jointQ) := by
    linear_combination e3
  rw [e1, e2, e4]
  calc ra ^ 2 * (1 - ca ^ 2) * (rb ^ 2 * (1 - cb ^ 2))
      = (ra * rb) ^ 2 * ((1 - ca ^ 2) * (1 - cb ^ 2)) := by ring
    _ ≤ (ra * rb) ^ 2 * (ca * cb + jointQ) ^ 2 :=
        mul_le_mul_of_nonneg_left key (sq_nonneg _)
    _ = (ra * rb * (ca * cb + jointQ)) ^ 2 := by ring

/-- 镜面情形的数值：`ra = qq`、`ta = pp`、`b` 的水平部分为 `(-ww, 0)`、`tb = rr`。 -/
theorem mirror_values {ta ra tb P R : ℝ} {x y : Fin 4 → ℝ}
    (hta : 0 < ta) (hra : 0 < ra) (htb : 0 < tb) (hR : 0 ≤ R)
    (na : ta ^ 2 + ra ^ 2 = 1) (nb : tb ^ 2 + P ^ 2 + R ^ 2 = 1)
    (hab : P ^ 2 + R ^ 2 ≤ ra ^ 2)
    (pa : ra ^ 2 - ta ^ 2 ≤ jointQ)
    (cab : ra * P + ta * tb ≤ jointQ)
    (hn : ∀ k, x k ^ 2 + y k ^ 2 = 1)
    (va : ∀ k, ra * x k ≤ jointQ) (vb : ∀ k, P * x k + R * y k ≤ jointQ)
    (hf : ∀ k l, k ≠ l → x k * x l + y k * y l ≤ jointQ) :
    ra = qq ∧ ta = pp ∧ P = -ww ∧ R = 0 ∧ tb = rr := by
  obtain ⟨rb, hrb⟩ : ∃ rb, Real.sqrt (P ^ 2 + R ^ 2) = rb := ⟨_, rfl⟩
  have hrb0 : 0 ≤ rb := by rw [← hrb]; exact Real.sqrt_nonneg _
  have hrb2 : rb ^ 2 = P ^ 2 + R ^ 2 := by rw [← hrb]; exact Real.sq_sqrt (by positivity)
  obtain ⟨hPrb, hPneg, hrbpos, hrbra, hrbw, hC0⟩ :=
    mv_bounds hta hra htb na nb hab pa cab hrb0 hrb2
  have hraw : ww ≤ ra := le_trans hrbw hrbra
  have hsum := mv_angles hra hrbpos hR hrb2 hPneg hrbw hraw hn va vb hf
  have hE := mv_poly hra hrbpos (by linarith [jq_lt_ww]) (by linarith [jq_lt_ww]) hsum
  have hC : 1 - jointQ ^ 2 ≤ ra ^ 2 + rb ^ 2 + 2 * jointQ * (ra * rb) := by
    have h1 : ta * tb ≤ jointQ + ra * rb := by linarith
    have h2 := pow_le_pow_left₀ (mul_nonneg hta.le htb.le) h1 2
    have e : (ta * tb) ^ 2 = (1 - ra ^ 2) * (1 - rb ^ 2) := by
      rw [mul_pow, show ta ^ 2 = 1 - ra ^ 2 by linarith, show tb ^ 2 = 1 - rb ^ 2 by linarith]
    rw [e] at h2
    nlinarith
  obtain ⟨hA, hB, -⟩ := conc_alg jq_quad (by linarith [jq_bounds.1])
    (by linarith [jq_bounds.2]) hra hrbpos hrbra (by linarith) hC hE
  have hra_eq : ra = qq := (sq_eq_sq₀ hra.le qq_pos.le).mp (by rw [hA, qq_sq])
  have hrb_eq : rb = ww := (sq_eq_sq₀ hrbpos.le ww_pos.le).mp (by rw [hB, ww_sq_lin])
  have hta_eq : ta = pp := (sq_eq_sq₀ hta.le pp_pos.le).mp (by rw [pp_sq]; linarith)
  have htb_eq : tb = rr := (sq_eq_sq₀ htb.le rr_pos.le).mp (by nlinarith [rr_ww, ww_sq_lin])
  have hP_eq : P = -ww := by
    rw [hra_eq, hta_eq, htb_eq, pp_rr] at cab
    have h1 : qq * P ≤ qq * -ww := by linarith [qq_ww]
    have h2 : P ≤ -ww := le_of_mul_le_mul_left h1 qq_pos
    rw [hrb_eq] at hPrb
    linarith
  have hR_eq : R = 0 := by
    have : R ^ 2 = 0 := by rw [hP_eq, hrb_eq] at hrb2; nlinarith
    exact pow_eq_zero_iff two_ne_zero |>.mp this
  exact ⟨hra_eq, hta_eq, hP_eq, hR_eq, htb_eq⟩

/-- 镜面情形的全部坐标：数值与四个固定点的位置。 -/
theorem mirror_core {ta ra tb P R : ℝ} {x y : Fin 4 → ℝ}
    (hta : 0 < ta) (hra : 0 < ra) (htb : 0 < tb) (hR : 0 ≤ R)
    (na : ta ^ 2 + ra ^ 2 = 1) (nb : tb ^ 2 + P ^ 2 + R ^ 2 = 1)
    (hab : P ^ 2 + R ^ 2 ≤ ra ^ 2)
    (pa : ra ^ 2 - ta ^ 2 ≤ jointQ)
    (cab : ra * P + ta * tb ≤ jointQ)
    (hn : ∀ k, x k ^ 2 + y k ^ 2 = 1)
    (va : ∀ k, ra * x k ≤ jointQ) (vb : ∀ k, P * x k + R * y k ≤ jointQ)
    (hf : ∀ k l, k ≠ l → x k * x l + y k * y l ≤ jointQ) :
    ra = qq ∧ ta = pp ∧ P = -ww ∧ R = 0 ∧ tb = rr ∧
      ∃ k1 k2 k3 k4 : Fin 4, x k1 = ww ∧ y k1 = rr ∧ x k2 = -qq ∧ y k2 = pp ∧
        x k3 = ww ∧ y k3 = -rr ∧ x k4 = -qq ∧ y k4 = -pp := by
  obtain ⟨h1, h2, h3, h4, h5⟩ :=
    mirror_values hta hra htb hR na nb hab pa cab hn va vb hf
  refine ⟨h1, h2, h3, h4, h5, ?_⟩
  have hxw : ∀ k, x k ≤ ww := by
    intro k
    have := va k
    rw [h1, ← qq_ww] at this
    exact le_of_mul_le_mul_left this qq_pos
  have hxq : ∀ k, -qq ≤ x k := by
    intro k
    have := vb k
    rw [h3, h4, zero_mul, add_zero, ← qq_ww] at this
    nlinarith [ww_pos]
  have hxq' : ∀ k, x k ≤ qq := fun k => (hxw k).trans ww_le_qq
  obtain ⟨U1, U2, D1, D2, d12, -, -, -, -, dd, sU1, sU2, sD1, sD2⟩ := split22 hn hxq' hf
  rcases pin_up (hn U1) (hn U2) sU1 sU2 (hxw U1) (hxw U2) (hxq U1) (hxq U2)
      (hf U1 U2 d12) with ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩ <;>
    rcases pin_dn (hn D1) (hn D2) sD1 sD2 (hxw D1) (hxw D2) (hxq D1) (hxq D2)
      (hf D1 D2 dd) with ⟨b1, b2, b3, b4⟩ | ⟨b1, b2, b3, b4⟩
  · exact ⟨U1, U2, D1, D2, a1, a2, a3, a4, b1, b2, b3, b4⟩
  · exact ⟨U1, U2, D2, D1, a1, a2, a3, a4, b3, b4, b1, b2⟩
  · exact ⟨U2, U1, D1, D2, a3, a4, a1, a2, b1, b2, b3, b4⟩
  · exact ⟨U2, U1, D2, D1, a3, a4, a1, a2, b3, b4, b1, b2⟩

end Sphere.Work.M805
