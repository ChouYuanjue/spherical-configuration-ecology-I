import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# M804：三个高度的可行性多项式

半转情形中三对点的高度 `x, y, z` 落在 `[-R, m]`，两两乘积不超过 `m`，其中
`2m² - 5m + 1 = 0`、`R = 1 - m`。水平投影共面给出 `P(x, y, z) ≥ 0`，这里证明反向：
`P` 对每个坐标都是凸的二次函数，弦在图像之上，由 `m + R = 1` 可把它写成
`P(t) = (m - t)P(-R) + (t + R)P(m) + c (t + R)(t - m)`，`c ≥ 0`。
逐坐标推到立方体的顶点得 `P ≤ 0`；取等时乘积约束使 `c > 0`，各坐标只能取端点，
两个坐标不能同为 `-R`，`(m, m, m)` 处 `P < 0`，故只剩 `(-R, m, m)` 的排列。
-/

namespace Sphere.Work.M804

/-- 三对点高度的可行性多项式。 -/
def Pz (m x y z : ℝ) : ℝ :=
  (1 - x ^ 2) * (m - y * z) ^ 2 + (1 - y ^ 2) * (m - z * x) ^ 2 +
    (1 - z ^ 2) * (m - x * y) ^ 2 + 2 * (m - x * y) * (m - y * z) * (m - z * x) -
      (1 - x ^ 2) * (1 - y ^ 2) * (1 - z ^ 2)

theorem Pz_swap12 (m x y z : ℝ) : Pz m x y z = Pz m y x z := by unfold Pz; ring
theorem Pz_swap13 (m x y z : ℝ) : Pz m x y z = Pz m z y x := by unfold Pz; ring
theorem Pz_swap23 (m x y z : ℝ) : Pz m x y z = Pz m x z y := by unfold Pz; ring

/-- 弦恒等式。 -/
theorem Pz_chord (m t y z : ℝ) :
    Pz m t y z = (m - t) * Pz m (-(1 - m)) y z + (t + (1 - m)) * Pz m m y z +
      (1 + m - 2 * y * z) * (1 - m + 2 * y * z) * ((t + (1 - m)) * (t - m)) := by
  unfold Pz; ring

/-- 本节固定的参数条件。 -/
structure Param (m : ℝ) : Prop where
  quad : 2 * m ^ 2 - 5 * m + 1 = 0
  lo : 0.2192 < m
  hi : m < 0.21925

variable {m : ℝ}

theorem Param.R_sq (hm : Param m) : 2 * (1 - m) ^ 2 = 1 + m := by
  linear_combination hm.quad

theorem prod_lower (hm : Param m) {y z : ℝ} (hy0 : -(1 - m) ≤ y) (hy1 : y ≤ m)
    (hz0 : -(1 - m) ≤ z) (hz1 : z ≤ m) : -((1 - m) * m) ≤ y * z := by
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ y + (1 - m)) (by linarith : (0 : ℝ) ≤ z + (1 - m)),
    mul_nonneg (by linarith : (0 : ℝ) ≤ m - y) (by linarith : (0 : ℝ) ≤ m - z), hm.lo, hm.hi]

theorem prod_upper (hm : Param m) {y z : ℝ} (hy0 : -(1 - m) ≤ y) (hy1 : y ≤ m)
    (hz0 : -(1 - m) ≤ z) (hz1 : z ≤ m) : y * z ≤ (1 - m) ^ 2 := by
  nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ y + (1 - m)) (by linarith : (0 : ℝ) ≤ m - z),
    mul_nonneg (by linarith : (0 : ℝ) ≤ m - y) (by linarith : (0 : ℝ) ≤ z + (1 - m)),
    mul_nonneg (by linarith : (0 : ℝ) ≤ y + (1 - m)) (by linarith : (0 : ℝ) ≤ z + (1 - m)),
    hm.lo, hm.hi]

theorem coef_nonneg (hm : Param m) {y z : ℝ} (hy0 : -(1 - m) ≤ y) (hy1 : y ≤ m)
    (hz0 : -(1 - m) ≤ z) (hz1 : z ≤ m) :
    0 ≤ (1 + m - 2 * y * z) * (1 - m + 2 * y * z) := by
  have h1 := prod_lower hm hy0 hy1 hz0 hz1
  have h2 := prod_upper hm hy0 hy1 hz0 hz1
  have hR := hm.R_sq
  have a : 0 ≤ 1 + m - 2 * y * z := by nlinarith
  have b : 0 ≤ 1 - m + 2 * y * z := by nlinarith [hm.lo, hm.hi]
  positivity

theorem coef_pos (hm : Param m) {y z : ℝ} (hy0 : -(1 - m) ≤ y) (hy1 : y ≤ m)
    (hz0 : -(1 - m) ≤ z) (hz1 : z ≤ m) (hyz : y * z ≤ m) :
    0 < (1 + m - 2 * y * z) * (1 - m + 2 * y * z) := by
  have h1 := prod_lower hm hy0 hy1 hz0 hz1
  have a : 0 < 1 + m - 2 * y * z := by linarith [hm.hi]
  have b : 0 < 1 - m + 2 * y * z := by nlinarith [hm.lo, hm.hi]
  positivity

/-- 弦在图像之上。 -/
theorem chord_le (hm : Param m) {t y z : ℝ} (ht0 : -(1 - m) ≤ t) (ht1 : t ≤ m)
    (hy0 : -(1 - m) ≤ y) (hy1 : y ≤ m) (hz0 : -(1 - m) ≤ z) (hz1 : z ≤ m)
    (h1 : Pz m (-(1 - m)) y z ≤ 0) (h2 : Pz m m y z ≤ 0) : Pz m t y z ≤ 0 := by
  rw [Pz_chord]
  have hc := coef_nonneg hm hy0 hy1 hz0 hz1
  have e1 : (m - t) * Pz m (-(1 - m)) y z ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) h1
  have e2 : (t + (1 - m)) * Pz m m y z ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) h2
  have e3 : (t + (1 - m)) * (t - m) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  have e4 := mul_nonpos_of_nonneg_of_nonpos hc e3
  linarith

/-! ## 顶点值 -/

theorem Pz_mmm (hm : Param m) : Pz m m m m < 0 := by
  have h : Pz m m m m = -((1 - m) ^ 4 * (2 * m + 1) ^ 2) := by unfold Pz; ring
  rw [h]
  have : 0 < (1 - m) ^ 4 * (2 * m + 1) ^ 2 := by
    have : 0 < 1 - m := by linarith [hm.hi]
    have : 0 < 2 * m + 1 := by linarith [hm.lo]
    positivity
  linarith

theorem Pz_Rmm (hm : Param m) : Pz m (-(1 - m)) m m = 0 := by
  unfold Pz
  linear_combination (-2 * m ^ 4 + 5 * m ^ 3 - m ^ 2 - 2 * m) * hm.quad

theorem Pz_RRm (hm : Param m) : Pz m (-(1 - m)) (-(1 - m)) m = 0 := by
  unfold Pz
  linear_combination (-2 * m ^ 4 + 9 * m ^ 3 - 9 * m ^ 2 - m + 1) * hm.quad

theorem Pz_RRR (hm : Param m) : Pz m (-(1 - m)) (-(1 - m)) (-(1 - m)) = 0 := by
  unfold Pz
  linear_combination (-2 * m ^ 4 + 13 * m ^ 3 - 25 * m ^ 2 + 14 * m - 2) * hm.quad

/-- 立方体顶点上 `P ≤ 0`。 -/
theorem Pz_vertex (hm : Param m) {a b c : ℝ} (ha : a = -(1 - m) ∨ a = m)
    (hb : b = -(1 - m) ∨ b = m) (hc : c = -(1 - m) ∨ c = m) : Pz m a b c ≤ 0 := by
  have v0 := (Pz_mmm hm).le
  have v1 := Pz_Rmm hm
  have v2 := Pz_RRm hm
  have v3 := Pz_RRR hm
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl
  · exact v3.le
  · exact v2.le
  · rw [Pz_swap23]; exact v2.le
  · exact v1.le
  · rw [Pz_swap13]; exact v2.le
  · rw [Pz_swap12]; exact v1.le
  · rw [Pz_swap13]; exact v1.le
  · exact v0

/-- 立方体上 `P ≤ 0`。 -/
theorem Pz_le (hm : Param m) {x y z : ℝ} (hx0 : -(1 - m) ≤ x) (hx1 : x ≤ m)
    (hy0 : -(1 - m) ≤ y) (hy1 : y ≤ m) (hz0 : -(1 - m) ≤ z) (hz1 : z ≤ m) :
    Pz m x y z ≤ 0 := by
  have hR0 : -(1 - m) ≤ m := by linarith [hm.lo]
  have hb (a : ℝ) (ha : a = -(1 - m) ∨ a = m) : -(1 - m) ≤ a ∧ a ≤ m := by
    rcases ha with rfl | rfl <;> constructor <;> linarith
  -- 先推第三个坐标，再推第二个
  have s2 (a b : ℝ) (ha : a = -(1 - m) ∨ a = m) (hb' : b = -(1 - m) ∨ b = m) :
      Pz m a b z ≤ 0 := by
    rw [Pz_swap13]
    exact chord_le hm hz0 hz1 (hb b hb').1 (hb b hb').2 (hb a ha).1 (hb a ha).2
      (by rw [← Pz_swap13]; exact Pz_vertex hm ha hb' (Or.inl rfl))
      (by rw [← Pz_swap13]; exact Pz_vertex hm ha hb' (Or.inr rfl))
  have s1 (a : ℝ) (ha : a = -(1 - m) ∨ a = m) : Pz m a y z ≤ 0 := by
    rw [Pz_swap12]
    exact chord_le hm hy0 hy1 (hb a ha).1 (hb a ha).2 hz0 hz1
      (by rw [← Pz_swap12]; exact s2 a _ ha (Or.inl rfl))
      (by rw [← Pz_swap12]; exact s2 a _ ha (Or.inr rfl))
  exact chord_le hm hx0 hx1 hy0 hy1 hz0 hz1 (s1 _ (Or.inl rfl)) (s1 _ (Or.inr rfl))

/-- 取等时第一个坐标只能是端点。 -/
theorem endpoint_of_eq (hm : Param m) {x y z : ℝ} (hx0 : -(1 - m) ≤ x) (hx1 : x ≤ m)
    (hy0 : -(1 - m) ≤ y) (hy1 : y ≤ m) (hz0 : -(1 - m) ≤ z) (hz1 : z ≤ m) (hyz : y * z ≤ m)
    (h0 : Pz m x y z = 0) : x = -(1 - m) ∨ x = m := by
  have hR0 : -(1 - m) ≤ m := by linarith [hm.lo]
  have p1 := Pz_le hm (le_refl _) hR0 hy0 hy1 hz0 hz1
  have p2 := Pz_le hm hR0 (le_refl m) hy0 hy1 hz0 hz1
  have hc := coef_pos hm hy0 hy1 hz0 hz1 hyz
  rw [Pz_chord] at h0
  have e1 : (m - x) * Pz m (-(1 - m)) y z ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) p1
  have e2 : (x + (1 - m)) * Pz m m y z ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) p2
  have e3 : (x + (1 - m)) * (x - m) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  have e4 := mul_nonpos_of_nonneg_of_nonpos hc.le e3
  have e5 : (1 + m - 2 * y * z) * (1 - m + 2 * y * z) * ((x + (1 - m)) * (x - m)) = 0 := by
    linarith
  rcases mul_eq_zero.mp e5 with h | h
  · exact absurd h hc.ne'
  · rcases mul_eq_zero.mp h with h | h
    · left; linarith
    · right; linarith

/-- 可行点上 `P ≤ 0`，且取等只在 `(-R, m, m)` 的排列处。 -/
theorem Pz_eq_zero (hm : Param m) {x y z : ℝ} (hx0 : -(1 - m) ≤ x) (hx1 : x ≤ m)
    (hy0 : -(1 - m) ≤ y) (hy1 : y ≤ m) (hz0 : -(1 - m) ≤ z) (hz1 : z ≤ m)
    (hxy : x * y ≤ m) (hyz : y * z ≤ m) (hzx : z * x ≤ m) (h0 : Pz m x y z = 0) :
    (x = -(1 - m) ∧ y = m ∧ z = m) ∨ (x = m ∧ y = -(1 - m) ∧ z = m) ∨
      (x = m ∧ y = m ∧ z = -(1 - m)) := by
  have ex := endpoint_of_eq hm hx0 hx1 hy0 hy1 hz0 hz1 hyz h0
  have ey := endpoint_of_eq hm hy0 hy1 hx0 hx1 hz0 hz1 (by linarith [mul_comm x z])
    (by rw [← Pz_swap12]; exact h0)
  have ez := endpoint_of_eq hm hz0 hz1 hy0 hy1 hx0 hx1 (by linarith [mul_comm y x])
    (by rw [← Pz_swap13]; exact h0)
  have hRR : m < (1 - m) * (1 - m) := by nlinarith [hm.R_sq, hm.lo, hm.hi]
  have hmmm := Pz_mmm hm
  rcases ex with rfl | rfl <;> rcases ey with rfl | rfl <;> rcases ez with rfl | rfl
  · exfalso; nlinarith
  · exfalso; nlinarith
  · exfalso; nlinarith
  · left; exact ⟨rfl, rfl, rfl⟩
  · exfalso; nlinarith
  · right; left; exact ⟨rfl, rfl, rfl⟩
  · right; right; exact ⟨rfl, rfl, rfl⟩
  · exfalso; linarith

end Sphere.Work.M804
