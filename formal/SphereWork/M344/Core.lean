import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# M344：二阶矩阵的核心估计

在水平平面的标准正交坐标中，第一层两长列组成矩阵 `M₁ = [[a₁, e₁], [b₁, d₁]]`，
坐标已转到 `e₁ = b₁` 且迹为正，所以 `M₁` 对称正定；第二层两长列组成
`M₂ = [[a₂, b₂], [c₂, d₂]]`，行列式为正。连同短列投影 `w`，二阶矩条件为
`M₁M₁ᵀ + M₂M₂ᵀ + wwᵀ = 2I`。记 `MᵢᵀMᵢ = cᵢI + A(rᵢ, sᵢ)`，`A` 为无迹对称矩阵。

* `m_bounds`：`m₁ + R_{2θ}m₂` 由短列控制，两层的 `|mᵢ|²` 都落在 `[0.956 d, 1.034 d]`。
* `angle`：极分解 `M₂ = R_θ S₂` 中 `U = a₂ + d₂ ≥ |V|`、`V = c₂ - b₂`；把无迹部分之和
  转过负的单角后比较两个分量，得 `V² ≤ 1.21 d U²`。
* `frob_aux`：由平方根公式 `S = pI + A(m)/(2p)`，Frobenius 距离不超过
  `2(p₁ - p₂)² + 4p₁p₂(1 - cos θ) + |m₁|²/p₁² + |m₂|²/p₂²`。
* `core_any`：给第二层作带符号的四分之一周转动，使 `U ≥ |V|` 成立。
-/

namespace Sphere.Work.M344

/-- 由行列式与无迹部分长度估计极分解标量 `p² = (c* + δ)/2`。 -/
theorem p_bounds (cs δ m2 d : ℝ) (hd : 0 < d) (hd1 : d ≤ 1 / 100)
    (hc0 : 1 - 0.563 * d ≤ cs) (hc1 : cs ≤ 1 + 0.5 * d) (hm : m2 ≤ 1.04 * d) (hm0 : 0 ≤ m2)
    (hδ : 0 < δ) (hδ2 : δ ^ 2 = cs ^ 2 - m2) :
    1 - 0.83 * d ≤ (cs + δ) / 2 ∧ (cs + δ) / 2 ≤ 1 + 0.5 * d := by
  have hδc : δ ≤ cs := by nlinarith
  constructor
  · -- `cs - δ = m2 / (cs + δ)`，且 `cs + δ ≥ 1.97`
    have hδl : 0.985 ≤ δ := by nlinarith
    have hsum : 1.97 ≤ cs + δ := by linarith
    have key : (cs - δ) * (cs + δ) = m2 := by nlinarith
    have : cs - δ ≤ 1.04 * d / 1.97 := by
      rw [le_div_iff₀ (by norm_num)]
      nlinarith
    nlinarith
  · linarith

/-- 二阶无迹部分：`|tl(W)|² ≤ (tr W / 2)²`。 -/
theorem tl_bound (x1 y1 x2 y2 : ℝ) :
    ((x1 ^ 2 + x2 ^ 2 - y1 ^ 2 - y2 ^ 2) / 2) ^ 2 + (x1 * y1 + x2 * y2) ^ 2 ≤
      ((x1 ^ 2 + y1 ^ 2 + x2 ^ 2 + y2 ^ 2) / 2) ^ 2 := by
  nlinarith [sq_nonneg (x1 * y2 - x2 * y1)]

/-- 两层无迹部分长度相近，各自落在 `[0.956 d, 1.034 d]`。 -/
theorem m_bounds (M1 M2 D d : ℝ) (hd : 0 < d) (hd1 : d ≤ 1 / 100)
    (hsum0 : 1.92 * d ≤ M1 + M2) (hsum1 : M1 + M2 ≤ 2.06 * d)
    (hD : (M1 - M2) ^ 2 ≤ 2 * (M1 + M2) * D) (hD0 : D ≤ (3.9 * d ^ 2) ^ 2) :
    0.956 * d ≤ M1 ∧ M1 ≤ 1.034 * d ∧ 0.956 * d ≤ M2 ∧ M2 ≤ 1.034 * d := by
  have hd3 : d ^ 3 ≤ 1 / 1000000 := by
    have : d ^ 3 ≤ (1 / 100) ^ 3 := by gcongr
    linarith [show ((1 : ℝ) / 100) ^ 3 = 1 / 1000000 by norm_num]
  have key : (M1 - M2) ^ 2 < (0.008 * d) ^ 2 := by
    calc (M1 - M2) ^ 2 ≤ 2 * (M1 + M2) * D := hD
      _ ≤ 2 * (2.06 * d) * (3.9 * d ^ 2) ^ 2 := by
          apply mul_le_mul (by linarith) hD0 (by nlinarith) (by linarith)
      _ = 62.6652 * d ^ 2 * d ^ 3 := by ring
      _ ≤ 62.6652 * d ^ 2 * (1 / 1000000) := by gcongr
      _ < (0.008 * d) ^ 2 := by nlinarith
  have u1 : M1 - M2 < 0.008 * d := by nlinarith [key]
  have u2 : -(0.008 * d) < M1 - M2 := by nlinarith [key]
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- 短列投影的二次界给出两层无迹部分之和的界。 -/
theorem n_bound (x1 y1 x2 y2 d : ℝ) (Hz : x1 ^ 2 + y1 ^ 2 + (x2 ^ 2 + y2 ^ 2) ≤ 7.8 * d ^ 2) :
    ((x1 ^ 2 + x2 ^ 2 - y1 ^ 2 - y2 ^ 2) / 2) ^ 2 + (x1 * y1 + x2 * y2) ^ 2 ≤
      (3.9 * d ^ 2) ^ 2 := by
  have t := tl_bound x1 y1 x2 y2
  have h0 : 0 ≤ (x1 ^ 2 + y1 ^ 2 + x2 ^ 2 + y2 ^ 2) / 2 := by positivity
  have : ((x1 ^ 2 + y1 ^ 2 + x2 ^ 2 + y2 ^ 2) / 2) ^ 2 ≤ (3.9 * d ^ 2) ^ 2 :=
    pow_le_pow_left₀ h0 (by linarith) 2
  linarith

/-- 两个平面向量的平方长度之差由其和控制。 -/
theorem diff_sq_le (r1 s1 nx ny : ℝ) :
    ((r1 ^ 2 + s1 ^ 2) - (nx ^ 2 + ny ^ 2)) ^ 2 ≤
      2 * ((r1 ^ 2 + s1 ^ 2) + (nx ^ 2 + ny ^ 2)) * ((r1 + nx) ^ 2 + (s1 + ny) ^ 2) := by
  have key : 2 * ((r1 ^ 2 + s1 ^ 2) + (nx ^ 2 + ny ^ 2)) * ((r1 + nx) ^ 2 + (s1 + ny) ^ 2) -
      ((r1 ^ 2 + s1 ^ 2) - (nx ^ 2 + ny ^ 2)) ^ 2 =
      ((r1 + nx) ^ 2 + (s1 + ny) ^ 2) ^ 2 +
        ((r1 + nx) * (s1 - ny) - (s1 + ny) * (r1 - nx)) ^ 2 := by ring
  have h0 : 0 ≤ ((r1 + nx) ^ 2 + (s1 + ny) ^ 2) ^ 2 +
      ((r1 + nx) * (s1 - ny) - (s1 + ny) * (r1 - nx)) ^ 2 := by positivity
  linarith

/-- 转角的平方界：旋转负半角后比较两个分量。 -/
theorem angle (r1 s1 r2 s2 U V ρ d : ℝ) (hd : 0 < d) (hd1 : d ≤ 1 / 100)
    (hX : (U * (r1 + r2) + V * (s1 - s2)) ^ 2 + (V * (r2 - r1) + U * (s1 + s2)) ^ 2 ≤
      ρ ^ 2 * (3.9 * d ^ 2) ^ 2)
    (hr : |r1| + |r2| ≤ 2.064 * d) (hs1 : 0.931 * d ≤ s1 ^ 2) (hs2 : 0.931 * d ≤ s2 ^ 2)
    (hU : 0 < U) (hVU : |V| ≤ U) (hρ : 0 < ρ) (hρ2 : ρ ^ 2 = U ^ 2 + V ^ 2) :
    V ^ 2 ≤ 1.21 * d * U ^ 2 := by
  have hV2 : V ^ 2 ≤ U ^ 2 := by
    rw [← sq_abs V]; exact pow_le_pow_left₀ (abs_nonneg V) hVU 2
  have hρU : ρ ≤ 1.5 * U := by nlinarith
  have he0 : 0 ≤ 3.9 * d ^ 2 * ρ := by positivity
  have hXa : |U * (r1 + r2) + V * (s1 - s2)| ≤ 3.9 * d ^ 2 * ρ :=
    abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (V * (r2 - r1) + U * (s1 + s2))]) he0
  have hYa : |V * (r2 - r1) + U * (s1 + s2)| ≤ 3.9 * d ^ 2 * ρ :=
    abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (U * (r1 + r2) + V * (s1 - s2))]) he0
  have hA : |V| * |s1 - s2| ≤ U * (|r1| + |r2|) + 3.9 * d ^ 2 * ρ := by
    have h1 : |U * (r1 + r2)| ≤ U * (|r1| + |r2|) := by
      rw [abs_mul, abs_of_pos hU]; gcongr; exact abs_add_le r1 r2
    have e : V * (s1 - s2) = (U * (r1 + r2) + V * (s1 - s2)) - U * (r1 + r2) := by ring
    rw [← abs_mul, e]
    calc _ ≤ |U * (r1 + r2) + V * (s1 - s2)| + |U * (r1 + r2)| := abs_sub _ _
      _ ≤ _ := by linarith
  have hB : |V| * |s1 + s2| ≤ U * (|r1| + |r2|) + 3.9 * d ^ 2 * ρ := by
    have h2 : |V * (r2 - r1)| ≤ |V| * (|r1| + |r2|) := by
      rw [abs_mul, add_comm |r1|]; gcongr; exact abs_sub r2 r1
    have h1 : U * |s1 + s2| ≤ |V| * (|r1| + |r2|) + 3.9 * d ^ 2 * ρ := by
      have e : U * (s1 + s2) = (V * (r2 - r1) + U * (s1 + s2)) - V * (r2 - r1) := by ring
      calc U * |s1 + s2| = |U * (s1 + s2)| := by rw [abs_mul, abs_of_pos hU]
        _ = |(V * (r2 - r1) + U * (s1 + s2)) - V * (r2 - r1)| := by rw [← e]
        _ ≤ |V * (r2 - r1) + U * (s1 + s2)| + |V * (r2 - r1)| := abs_sub _ _
        _ ≤ _ := by linarith
    have h3 : |V| * |s1 + s2| ≤ U * |s1 + s2| := by gcongr
    have h4 : |V| * (|r1| + |r2|) ≤ U * (|r1| + |r2|) := by gcongr
    linarith
  have hsplit : |s1| + |s2| = |s1 - s2| ∨ |s1| + |s2| = |s1 + s2| := by
    rcases le_total 0 s1 with h1 | h1 <;> rcases le_total 0 s2 with h2 | h2
    · right; rw [abs_of_nonneg h1, abs_of_nonneg h2, abs_of_nonneg (add_nonneg h1 h2)]
    · left
      rw [abs_of_nonneg h1, abs_of_nonpos h2, abs_of_nonneg (by linarith : (0 : ℝ) ≤ s1 - s2)]
      ring
    · left
      rw [abs_of_nonpos h1, abs_of_nonneg h2, abs_of_nonpos (by linarith : s1 - s2 ≤ 0)]
      ring
    · right
      rw [abs_of_nonpos h1, abs_of_nonpos h2, abs_of_nonpos (by linarith : s1 + s2 ≤ 0)]
      ring
  have key : |V| * (|s1| + |s2|) ≤ U * (2.1225 * d) := by
    have h5 : |V| * (|s1| + |s2|) ≤ U * (|r1| + |r2|) + 3.9 * d ^ 2 * ρ := by
      rcases hsplit with h | h <;> rw [h] <;> assumption
    have h6 : U * (|r1| + |r2|) ≤ U * (2.064 * d) := by gcongr
    have h7 : 3.9 * d ^ 2 * ρ ≤ 3.9 * d ^ 2 * (1.5 * U) := by gcongr
    have h8 : 3.9 * d ^ 2 * (1.5 * U) ≤ U * (0.0585 * d) := by
      have : d ^ 2 ≤ d / 100 := by nlinarith
      nlinarith
    linarith
  have hp : 0.931 * d ≤ |s1| * |s2| := by
    have h8 : (0.931 * d) ^ 2 ≤ (|s1| * |s2|) ^ 2 := by
      have e : (|s1| * |s2|) ^ 2 = s1 ^ 2 * s2 ^ 2 := by rw [mul_pow, sq_abs, sq_abs]
      rw [e, sq]
      exact mul_le_mul hs1 hs2 (by positivity) (by positivity)
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) h8
  have hss : 3.724 * d ≤ (|s1| + |s2|) ^ 2 := by
    have : (|s1| + |s2|) ^ 2 = s1 ^ 2 + s2 ^ 2 + 2 * (|s1| * |s2|) := by
      rw [add_sq, sq_abs, sq_abs]; ring
    rw [this]; linarith
  have hk2 : (|V| * (|s1| + |s2|)) ^ 2 ≤ (U * (2.1225 * d)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) key 2
  rw [mul_pow, sq_abs] at hk2
  have h9 : V ^ 2 * (3.724 * d) ≤ V ^ 2 * (|s1| + |s2|) ^ 2 := by gcongr
  nlinarith

/-- Frobenius 距离的代数上界；`R = U² + V²`，无须开方。 -/
theorem frob_aux (P R U V r1 s1 r2 s2 cs1 cs2 T F : ℝ) (hP : 0 < P) (hR : 0 < R)
    (h1 : F = 2 * cs1 + 2 * cs2 - 2 * T)
    (h2 : 4 * P ^ 2 * cs1 = 4 * P ^ 4 + (r1 ^ 2 + s1 ^ 2))
    (h3 : R * cs2 = R ^ 2 / 4 + (r2 ^ 2 + s2 ^ 2))
    (h4 : P * R * T = P ^ 2 * U * R + (r1 * (U * r2 - V * s2) + s1 * (U * s2 + V * r2)))
    (h5 : (U * r2 - V * s2) ^ 2 + (U * s2 + V * r2) ^ 2 = R * (r2 ^ 2 + s2 ^ 2)) :
    F ≤ 2 * P ^ 2 + R / 2 - 2 * P * U + (r1 ^ 2 + s1 ^ 2) / P ^ 2 +
      4 * (r2 ^ 2 + s2 ^ 2) / R := by
  have e1 : cs1 = P ^ 2 + (r1 ^ 2 + s1 ^ 2) / (4 * P ^ 2) := by
    rw [← sub_eq_iff_eq_add', eq_div_iff (by positivity)]; linear_combination h2
  have e3 : cs2 = R / 4 + (r2 ^ 2 + s2 ^ 2) / R := by
    rw [← sub_eq_iff_eq_add', eq_div_iff hR.ne']; linear_combination h3
  have e4 : T = P * U + (r1 * (U * r2 - V * s2) + s1 * (U * s2 + V * r2)) / (P * R) := by
    rw [← sub_eq_iff_eq_add', eq_div_iff (by positivity)]; linear_combination h4
  have hS : (R * r1 + 2 * P * (U * r2 - V * s2)) ^ 2 + (R * s1 + 2 * P * (U * s2 + V * r2)) ^ 2 =
      R ^ 2 * (r1 ^ 2 + s1 ^ 2) + 4 * P * R * (r1 * (U * r2 - V * s2) + s1 * (U * s2 + V * r2)) +
        4 * P ^ 2 * R * (r2 ^ 2 + s2 ^ 2) := by linear_combination 4 * P ^ 2 * h5
  have hsos : 0 ≤ (R ^ 2 * (r1 ^ 2 + s1 ^ 2) +
      4 * P * R * (r1 * (U * r2 - V * s2) + s1 * (U * s2 + V * r2)) +
        4 * P ^ 2 * R * (r2 ^ 2 + s2 ^ 2)) / (2 * P ^ 2 * R ^ 2) := by
    rw [← hS]; positivity
  have eq : 2 * P ^ 2 + R / 2 - 2 * P * U + (r1 ^ 2 + s1 ^ 2) / P ^ 2 +
      4 * (r2 ^ 2 + s2 ^ 2) / R - F = (R ^ 2 * (r1 ^ 2 + s1 ^ 2) +
      4 * P * R * (r1 * (U * r2 - V * s2) + s1 * (U * s2 + V * r2)) +
        4 * P ^ 2 * R * (r2 ^ 2 + s2 ^ 2)) / (2 * P ^ 2 * R ^ 2) := by
    rw [h1, e1, e3, e4]; field_simp; ring
  linarith

/-- 最后的数值合并。 -/
theorem final_num (P1 P2 U V d M1 M2 : ℝ) (hd : 0 < d) (hd1 : d ≤ 1 / 100)
    (hP1 : 0 < P1) (hP2 : 0 < P2)
    (p1l : 1 - 0.83 * d ≤ P1 ^ 2) (p1u : P1 ^ 2 ≤ 1 + 0.5 * d)
    (p2l : 1 - 0.83 * d ≤ P2 ^ 2) (p2u : P2 ^ 2 ≤ 1 + 0.5 * d)
    (hU : 0 < U) (hρ : (2 * P2) ^ 2 = U ^ 2 + V ^ 2) (hV : V ^ 2 ≤ 1.21 * d * U ^ 2)
    (hM1 : 0 ≤ M1) (hM2 : 0 ≤ M2) (hM : M1 + M2 ≤ 2.06 * d) :
    2 * P1 ^ 2 + (U ^ 2 + V ^ 2) / 2 - 2 * P1 * U + M1 / P1 ^ 2 +
      4 * M2 / (U ^ 2 + V ^ 2) < 4.6 * d := by
  rw [← hρ]
  have e : 2 * P1 ^ 2 + (2 * P2) ^ 2 / 2 - 2 * P1 * U =
      2 * (P1 - P2) ^ 2 + 2 * P1 * (2 * P2 - U) := by ring
  have hUle : U ≤ 2 * P2 := by nlinarith
  have hgap : 2 * P2 - U ≤ 0.605 * d * U := by
    have h1 : (2 * P2 - U) * (2 * U) ≤ V ^ 2 := by nlinarith
    nlinarith
  have hrot : 2 * P1 * (2 * P2 - U) ≤ 2.4321 * d := by
    have hPP : P1 * P2 ≤ 1 + 0.5 * d := by nlinarith [sq_nonneg (P1 - P2)]
    have h1 : 2 * P1 * (2 * P2 - U) ≤ 2 * P1 * (0.605 * d * U) := by gcongr
    have h2 : 2 * P1 * (0.605 * d * U) ≤ 2 * P1 * (0.605 * d * (2 * P2)) := by gcongr
    have h3 : 2 * P1 * (0.605 * d * (2 * P2)) = 2.42 * d * (P1 * P2) := by ring
    have h4 : 2.42 * d * (P1 * P2) ≤ 2.42 * d * (1 + 0.5 * d) := by gcongr
    nlinarith
  have hdiff : 2 * (P1 - P2) ^ 2 ≤ 0.009 * d := by
    have hs : 3.96 ≤ (P1 + P2) ^ 2 := by nlinarith
    have hq : (P1 ^ 2 - P2 ^ 2) ^ 2 ≤ (1.33 * d) ^ 2 := sq_le_sq' (by linarith) (by linarith)
    have e2 : (P1 - P2) ^ 2 * (P1 + P2) ^ 2 = (P1 ^ 2 - P2 ^ 2) ^ 2 := by ring
    have h5 : (P1 - P2) ^ 2 * 3.96 ≤ (P1 - P2) ^ 2 * (P1 + P2) ^ 2 := by gcongr
    nlinarith
  have hm : M1 / P1 ^ 2 + 4 * M2 / (2 * P2) ^ 2 ≤ 2.0773 * d := by
    have e3 : 4 * M2 / (2 * P2) ^ 2 = M2 / P2 ^ 2 := by field_simp; ring
    rw [e3]
    have hl : 0 < 1 - 0.83 * d := by linarith
    have h1 : M1 / P1 ^ 2 ≤ M1 / (1 - 0.83 * d) := div_le_div_of_nonneg_left hM1 hl p1l
    have h2 : M2 / P2 ^ 2 ≤ M2 / (1 - 0.83 * d) := div_le_div_of_nonneg_left hM2 hl p2l
    have h3 : M1 / (1 - 0.83 * d) + M2 / (1 - 0.83 * d) ≤ 2.0773 * d := by
      rw [← add_div, div_le_iff₀ hl]
      nlinarith
    linarith
  linarith

/-- 核心估计。第一层的两列为 `f₀ = (a₁, b₁)`、`f₁ = (e₁, d₁)`，其矩阵对称
（`e₁ = b₁`）且正定；第二层为 `G₀ = (a₂, c₂)`、`G₁ = (b₂, d₂)`，满足 `U ≥ |V|`；
`(x₁, y₁)`、`(x₂, y₂)` 是两层短列的投影。 -/
theorem core (a1 b1 e1 d1 a2 b2 c2 d2 x1 y1 x2 y2 d : ℝ) (hd : 0 < d) (hd1 : d ≤ 1 / 100)
    (Hsym : e1 = b1)
    (H11 : a1 ^ 2 + e1 ^ 2 + a2 ^ 2 + b2 ^ 2 + x1 ^ 2 + x2 ^ 2 = 2)
    (H22 : b1 ^ 2 + d1 ^ 2 + c2 ^ 2 + d2 ^ 2 + y1 ^ 2 + y2 ^ 2 = 2)
    (H12 : a1 * b1 + e1 * d1 + a2 * c2 + b2 * d2 + x1 * y1 + x2 * y2 = 0)
    (Hz : x1 ^ 2 + y1 ^ 2 + (x2 ^ 2 + y2 ^ 2) ≤ 7.8 * d ^ 2)
    (Hc1 : 1 - 0.563 * d ≤ (a1 ^ 2 + b1 ^ 2 + (e1 ^ 2 + d1 ^ 2)) / 2)
    (Hc1' : (a1 ^ 2 + b1 ^ 2 + (e1 ^ 2 + d1 ^ 2)) / 2 ≤ 1 + 0.5 * d)
    (Hc2 : 1 - 0.563 * d ≤ (a2 ^ 2 + c2 ^ 2 + (b2 ^ 2 + d2 ^ 2)) / 2)
    (Hc2' : (a2 ^ 2 + c2 ^ 2 + (b2 ^ 2 + d2 ^ 2)) / 2 ≤ 1 + 0.5 * d)
    (Hr : |(a1 ^ 2 + b1 ^ 2 - (e1 ^ 2 + d1 ^ 2)) / 2| +
      |(a2 ^ 2 + c2 ^ 2 - (b2 ^ 2 + d2 ^ 2)) / 2| ≤ 2.064 * d)
    (Hr1 : |(a1 ^ 2 + b1 ^ 2 - (e1 ^ 2 + d1 ^ 2)) / 2| ≤ 1.563 * d)
    (Hr2 : |(a2 ^ 2 + c2 ^ 2 - (b2 ^ 2 + d2 ^ 2)) / 2| ≤ 1.563 * d)
    (Hs : 1.92 * d ≤ (a1 * e1 + b1 * d1) ^ 2 + (a2 * b2 + c2 * d2) ^ 2)
    (Hm : ((a1 ^ 2 + b1 ^ 2 - (e1 ^ 2 + d1 ^ 2)) / 2) ^ 2 + (a1 * e1 + b1 * d1) ^ 2 +
      (((a2 ^ 2 + c2 ^ 2 - (b2 ^ 2 + d2 ^ 2)) / 2) ^ 2 + (a2 * b2 + c2 * d2) ^ 2) ≤ 2.06 * d)
    (Hdet1 : 0 < a1 * d1 - e1 * b1) (Htr1 : 0 < a1 + d1) (Hdet2 : 0 < a2 * d2 - b2 * c2)
    (HU : |c2 - b2| ≤ a2 + d2) :
    (a1 - a2) ^ 2 + (b1 - c2) ^ 2 + ((e1 - b2) ^ 2 + (d1 - d2) ^ 2) < 4.6 * d := by
  subst e1
  generalize hr1 : (a1 ^ 2 + b1 ^ 2 - (b1 ^ 2 + d1 ^ 2)) / 2 = r1 at Hr Hr1 Hm
  generalize hs1 : a1 * b1 + b1 * d1 = s1 at Hs Hm
  generalize hr2 : (a2 ^ 2 + c2 ^ 2 - (b2 ^ 2 + d2 ^ 2)) / 2 = r2 at Hr Hr2 Hm
  generalize hs2 : a2 * b2 + c2 * d2 = s2 at Hs Hm
  generalize hcs1 : (a1 ^ 2 + b1 ^ 2 + (b1 ^ 2 + d1 ^ 2)) / 2 = cs1 at Hc1 Hc1'
  generalize hcs2 : (a2 ^ 2 + c2 ^ 2 + (b2 ^ 2 + d2 ^ 2)) / 2 = cs2 at Hc2 Hc2'
  generalize hU : a2 + d2 = U at HU
  generalize hV : c2 - b2 = V at HU
  obtain ⟨nx, hnx⟩ : ∃ nx, (a2 ^ 2 + b2 ^ 2 - c2 ^ 2 - d2 ^ 2) / 2 = nx := ⟨_, rfl⟩
  obtain ⟨ny, hny⟩ : ∃ ny, a2 * c2 + b2 * d2 = ny := ⟨_, rfl⟩
  -- 二阶矩条件的无迹部分：`m₁ + R_{2θ} m₂` 很小
  have hN : (r1 + nx) ^ 2 + (s1 + ny) ^ 2 ≤ (3.9 * d ^ 2) ^ 2 := by
    have e1 : r1 + nx = -((x1 ^ 2 + x2 ^ 2 - y1 ^ 2 - y2 ^ 2) / 2) := by
      rw [← hr1, ← hnx]; linear_combination (1 / 2 : ℝ) * H11 - (1 / 2 : ℝ) * H22
    have e2 : s1 + ny = -(x1 * y1 + x2 * y2) := by
      rw [← hs1, ← hny]; linear_combination H12
    rw [e1, e2, neg_sq, neg_sq]; exact n_bound x1 y1 x2 y2 d Hz
  have hn2 : nx ^ 2 + ny ^ 2 = r2 ^ 2 + s2 ^ 2 := by
    rw [← hnx, ← hny, ← hr2, ← hs2]; ring
  have hD := diff_sq_le r1 s1 nx ny
  rw [hn2] at hD
  have hsum0 : 1.92 * d ≤ (r1 ^ 2 + s1 ^ 2) + (r2 ^ 2 + s2 ^ 2) := by
    nlinarith only [Hs, sq_nonneg r1, sq_nonneg r2]
  have hsum1 : (r1 ^ 2 + s1 ^ 2) + (r2 ^ 2 + s2 ^ 2) ≤ 2.06 * d := by linarith only [Hm]
  obtain ⟨m1l, m1u, m2l, m2u⟩ := m_bounds _ _ _ d hd hd1 hsum0 hsum1 hD hN
  have hr1sq : r1 ^ 2 ≤ (1.563 * d) ^ 2 := by
    have := abs_le.mp Hr1; exact sq_le_sq' this.1 this.2
  have hr2sq : r2 ^ 2 ≤ (1.563 * d) ^ 2 := by
    have := abs_le.mp Hr2; exact sq_le_sq' this.1 this.2
  have hs1l : 0.931 * d ≤ s1 ^ 2 := by nlinarith only [m1l, hr1sq, hd, hd1]
  have hs2l : 0.931 * d ≤ s2 ^ 2 := by nlinarith only [m2l, hr2sq, hd, hd1]
  -- 两层的极分解标量
  have hδ1sq : (a1 * d1 - b1 * b1) ^ 2 = cs1 ^ 2 - (r1 ^ 2 + s1 ^ 2) := by
    rw [← hcs1, ← hr1, ← hs1]; ring
  obtain ⟨p1l, p1u⟩ := p_bounds cs1 (a1 * d1 - b1 * b1) (r1 ^ 2 + s1 ^ 2) d hd hd1 Hc1 Hc1'
    (by linarith only [m1u, hd]) (by positivity) Hdet1 hδ1sq
  have hP1 : ((a1 + d1) / 2) ^ 2 = (cs1 + (a1 * d1 - b1 * b1)) / 2 := by rw [← hcs1]; ring
  have hδ2sq : (a2 * d2 - b2 * c2) ^ 2 = cs2 ^ 2 - (r2 ^ 2 + s2 ^ 2) := by
    rw [← hcs2, ← hr2, ← hs2]; ring
  obtain ⟨p2l, p2u⟩ := p_bounds cs2 (a2 * d2 - b2 * c2) (r2 ^ 2 + s2 ^ 2) d hd hd1 Hc2 Hc2'
    (by linarith only [m2u, hd]) (by positivity) Hdet2 hδ2sq
  have hUV : U ^ 2 + V ^ 2 = 2 * cs2 + 2 * (a2 * d2 - b2 * c2) := by
    rw [← hU, ← hV, ← hcs2]; ring
  have hUVpos : 0 < U ^ 2 + V ^ 2 := by rw [hUV]; linarith only [Hc2, Hdet2, hd, hd1]
  obtain ⟨ρ, hρdef⟩ : ∃ ρ, Real.sqrt (U ^ 2 + V ^ 2) = ρ := ⟨_, rfl⟩
  have hρ2 : ρ ^ 2 = U ^ 2 + V ^ 2 := by rw [← hρdef]; exact Real.sq_sqrt hUVpos.le
  have hρ0 : 0 < ρ := by rw [← hρdef]; exact Real.sqrt_pos.mpr hUVpos
  have hUpos : 0 < U := by
    rcases lt_or_ge 0 U with h | h
    · exact h
    · exfalso
      have hv0 : V = 0 := abs_nonpos_iff.mp (le_trans HU h)
      have hu0 : U = 0 := le_antisymm h (le_trans (abs_nonneg V) HU)
      rw [hv0, hu0] at hUVpos; norm_num at hUVpos
  have hP2 : (ρ / 2) ^ 2 = (cs2 + (a2 * d2 - b2 * c2)) / 2 := by
    rw [div_pow, hρ2, hUV]; ring
  -- 转角
  have hX : (U * (r1 + r2) + V * (s1 - s2)) ^ 2 + (V * (r2 - r1) + U * (s1 + s2)) ^ 2 ≤
      ρ ^ 2 * (3.9 * d ^ 2) ^ 2 := by
    have e1 : U * (r1 + r2) + V * (s1 - s2) = U * (r1 + nx) + V * (s1 + ny) := by
      rw [← hU, ← hV, ← hr1, ← hr2, ← hs1, ← hs2, ← hnx, ← hny]; ring
    have e2 : V * (r2 - r1) + U * (s1 + s2) = -V * (r1 + nx) + U * (s1 + ny) := by
      rw [← hU, ← hV, ← hr1, ← hr2, ← hs1, ← hs2, ← hnx, ← hny]; ring
    have e3 : (U * (r1 + nx) + V * (s1 + ny)) ^ 2 + (-V * (r1 + nx) + U * (s1 + ny)) ^ 2 =
        (U ^ 2 + V ^ 2) * ((r1 + nx) ^ 2 + (s1 + ny) ^ 2) := by ring
    rw [e1, e2, e3, hρ2]
    exact mul_le_mul_of_nonneg_left hN hUVpos.le
  have hVU2 := angle r1 s1 r2 s2 U V ρ d hd hd1 hX Hr hs1l hs2l hUpos HU hρ0 hρ2
  -- Frobenius 距离
  have hfrob := frob_aux ((a1 + d1) / 2) (U ^ 2 + V ^ 2) U V r1 s1 r2 s2 cs1 cs2
    (a1 * a2 + b1 * c2 + b1 * b2 + d1 * d2)
    ((a1 - a2) ^ 2 + (b1 - c2) ^ 2 + ((b1 - b2) ^ 2 + (d1 - d2) ^ 2))
    (half_pos Htr1) hUVpos (by rw [← hcs1, ← hcs2]; ring) (by rw [← hcs1, ← hr1, ← hs1]; ring)
    (by rw [← hcs2, ← hr2, ← hs2, ← hU, ← hV]; ring)
    (by rw [← hU, ← hV, ← hr1, ← hr2, ← hs1, ← hs2]; ring) (by ring)
  have hfin := final_num ((a1 + d1) / 2) (ρ / 2) U V d (r1 ^ 2 + s1 ^ 2) (r2 ^ 2 + s2 ^ 2) hd hd1
    (half_pos Htr1) (half_pos hρ0) (by rw [hP1]; exact p1l) (by rw [hP1]; exact p1u)
    (by rw [hP2]; exact p2l) (by rw [hP2]; exact p2u) hUpos
    (by rw [show 2 * (ρ / 2) = ρ by ring, hρ2]) hVU2 (by positivity) (by positivity) hsum1
  linarith only [hfrob, hfin]

/-- 第二层转正四分之一周 `(G₀, G₁) ↦ (G₁, -G₀)`。 -/
theorem core_turn1 (a1 b1 e1 d1 a2 b2 c2 d2 x1 y1 x2 y2 d : ℝ) (hd : 0 < d) (hd1 : d ≤ 1 / 100)
    (Hsym : e1 = b1)
    (H11 : a1 ^ 2 + e1 ^ 2 + a2 ^ 2 + b2 ^ 2 + x1 ^ 2 + x2 ^ 2 = 2)
    (H22 : b1 ^ 2 + d1 ^ 2 + c2 ^ 2 + d2 ^ 2 + y1 ^ 2 + y2 ^ 2 = 2)
    (H12 : a1 * b1 + e1 * d1 + a2 * c2 + b2 * d2 + x1 * y1 + x2 * y2 = 0)
    (Hz : x1 ^ 2 + y1 ^ 2 + (x2 ^ 2 + y2 ^ 2) ≤ 7.8 * d ^ 2)
    (Hc1 : 1 - 0.563 * d ≤ (a1 ^ 2 + b1 ^ 2 + (e1 ^ 2 + d1 ^ 2)) / 2)
    (Hc1' : (a1 ^ 2 + b1 ^ 2 + (e1 ^ 2 + d1 ^ 2)) / 2 ≤ 1 + 0.5 * d)
    (Hc2 : 1 - 0.563 * d ≤ (a2 ^ 2 + c2 ^ 2 + (b2 ^ 2 + d2 ^ 2)) / 2)
    (Hc2' : (a2 ^ 2 + c2 ^ 2 + (b2 ^ 2 + d2 ^ 2)) / 2 ≤ 1 + 0.5 * d)
    (Hr : |(a1 ^ 2 + b1 ^ 2 - (e1 ^ 2 + d1 ^ 2)) / 2| +
      |(a2 ^ 2 + c2 ^ 2 - (b2 ^ 2 + d2 ^ 2)) / 2| ≤ 2.064 * d)
    (Hr1 : |(a1 ^ 2 + b1 ^ 2 - (e1 ^ 2 + d1 ^ 2)) / 2| ≤ 1.563 * d)
    (Hr2 : |(a2 ^ 2 + c2 ^ 2 - (b2 ^ 2 + d2 ^ 2)) / 2| ≤ 1.563 * d)
    (Hs : 1.92 * d ≤ (a1 * e1 + b1 * d1) ^ 2 + (a2 * b2 + c2 * d2) ^ 2)
    (Hm : ((a1 ^ 2 + b1 ^ 2 - (e1 ^ 2 + d1 ^ 2)) / 2) ^ 2 + (a1 * e1 + b1 * d1) ^ 2 +
      (((a2 ^ 2 + c2 ^ 2 - (b2 ^ 2 + d2 ^ 2)) / 2) ^ 2 + (a2 * b2 + c2 * d2) ^ 2) ≤ 2.06 * d)
    (Hdet1 : 0 < a1 * d1 - e1 * b1) (Htr1 : 0 < a1 + d1) (Hdet2 : 0 < a2 * d2 - b2 * c2)
    (HU : |a2 + d2| ≤ b2 - c2) :
    (a1 - b2) ^ 2 + (b1 - d2) ^ 2 + ((e1 + a2) ^ 2 + (d1 + c2) ^ 2) < 4.6 * d := by
  have er : (b2 ^ 2 + d2 ^ 2 - ((-a2) ^ 2 + (-c2) ^ 2)) / 2 =
      -((a2 ^ 2 + c2 ^ 2 - (b2 ^ 2 + d2 ^ 2)) / 2) := by ring
  have hk := core a1 b1 e1 d1 b2 (-a2) d2 (-c2) x1 y1 x2 y2 d hd hd1 Hsym
    (by linarith only [H11]) (by linarith only [H22]) (by linarith only [H12]) Hz Hc1 Hc1'
    (by linarith only [Hc2]) (by linarith only [Hc2'])
    (by rw [er, abs_neg]; exact Hr) Hr1 (by rw [er, abs_neg]; exact Hr2) (by linarith only [Hs])
    (by rw [er]; linarith only [Hm]) Hdet1 Htr1 (by linarith only [Hdet2])
    (by rw [show d2 - -a2 = a2 + d2 by ring]; linarith only [HU])
  calc _ = (a1 - b2) ^ 2 + (b1 - d2) ^ 2 + ((e1 - -a2) ^ 2 + (d1 - -c2) ^ 2) := by ring
    _ < 4.6 * d := hk

/-- 第二层转半周 `(G₀, G₁) ↦ (-G₀, -G₁)`。 -/
theorem core_turn2 (a1 b1 e1 d1 a2 b2 c2 d2 x1 y1 x2 y2 d : ℝ) (hd : 0 < d) (hd1 : d ≤ 1 / 100)
    (Hsym : e1 = b1)
    (H11 : a1 ^ 2 + e1 ^ 2 + a2 ^ 2 + b2 ^ 2 + x1 ^ 2 + x2 ^ 2 = 2)
    (H22 : b1 ^ 2 + d1 ^ 2 + c2 ^ 2 + d2 ^ 2 + y1 ^ 2 + y2 ^ 2 = 2)
    (H12 : a1 * b1 + e1 * d1 + a2 * c2 + b2 * d2 + x1 * y1 + x2 * y2 = 0)
    (Hz : x1 ^ 2 + y1 ^ 2 + (x2 ^ 2 + y2 ^ 2) ≤ 7.8 * d ^ 2)
    (Hc1 : 1 - 0.563 * d ≤ (a1 ^ 2 + b1 ^ 2 + (e1 ^ 2 + d1 ^ 2)) / 2)
    (Hc1' : (a1 ^ 2 + b1 ^ 2 + (e1 ^ 2 + d1 ^ 2)) / 2 ≤ 1 + 0.5 * d)
    (Hc2 : 1 - 0.563 * d ≤ (a2 ^ 2 + c2 ^ 2 + (b2 ^ 2 + d2 ^ 2)) / 2)
    (Hc2' : (a2 ^ 2 + c2 ^ 2 + (b2 ^ 2 + d2 ^ 2)) / 2 ≤ 1 + 0.5 * d)
    (Hr : |(a1 ^ 2 + b1 ^ 2 - (e1 ^ 2 + d1 ^ 2)) / 2| +
      |(a2 ^ 2 + c2 ^ 2 - (b2 ^ 2 + d2 ^ 2)) / 2| ≤ 2.064 * d)
    (Hr1 : |(a1 ^ 2 + b1 ^ 2 - (e1 ^ 2 + d1 ^ 2)) / 2| ≤ 1.563 * d)
    (Hr2 : |(a2 ^ 2 + c2 ^ 2 - (b2 ^ 2 + d2 ^ 2)) / 2| ≤ 1.563 * d)
    (Hs : 1.92 * d ≤ (a1 * e1 + b1 * d1) ^ 2 + (a2 * b2 + c2 * d2) ^ 2)
    (Hm : ((a1 ^ 2 + b1 ^ 2 - (e1 ^ 2 + d1 ^ 2)) / 2) ^ 2 + (a1 * e1 + b1 * d1) ^ 2 +
      (((a2 ^ 2 + c2 ^ 2 - (b2 ^ 2 + d2 ^ 2)) / 2) ^ 2 + (a2 * b2 + c2 * d2) ^ 2) ≤ 2.06 * d)
    (Hdet1 : 0 < a1 * d1 - e1 * b1) (Htr1 : 0 < a1 + d1) (Hdet2 : 0 < a2 * d2 - b2 * c2)
    (HU : |c2 - b2| ≤ -(a2 + d2)) :
    (a1 + a2) ^ 2 + (b1 + c2) ^ 2 + ((e1 + b2) ^ 2 + (d1 + d2) ^ 2) < 4.6 * d := by
  have er : ((-a2) ^ 2 + (-c2) ^ 2 - ((-b2) ^ 2 + (-d2) ^ 2)) / 2 =
      (a2 ^ 2 + c2 ^ 2 - (b2 ^ 2 + d2 ^ 2)) / 2 := by ring
  have hk := core a1 b1 e1 d1 (-a2) (-b2) (-c2) (-d2) x1 y1 x2 y2 d hd hd1 Hsym
    (by linarith only [H11]) (by linarith only [H22]) (by linarith only [H12]) Hz Hc1 Hc1'
    (by linarith only [Hc2]) (by linarith only [Hc2'])
    (by rw [er]; exact Hr) Hr1 (by rw [er]; exact Hr2) (by linarith only [Hs])
    (by rw [er]; linarith only [Hm]) Hdet1 Htr1 (by linarith only [Hdet2])
    (by rw [show -c2 - -b2 = -(c2 - b2) by ring, abs_neg]; linarith only [HU])
  calc _ = (a1 - -a2) ^ 2 + (b1 - -c2) ^ 2 + ((e1 - -b2) ^ 2 + (d1 - -d2) ^ 2) := by ring
    _ < 4.6 * d := hk

/-- 第二层转负四分之一周 `(G₀, G₁) ↦ (-G₁, G₀)`。 -/
theorem core_turn3 (a1 b1 e1 d1 a2 b2 c2 d2 x1 y1 x2 y2 d : ℝ) (hd : 0 < d) (hd1 : d ≤ 1 / 100)
    (Hsym : e1 = b1)
    (H11 : a1 ^ 2 + e1 ^ 2 + a2 ^ 2 + b2 ^ 2 + x1 ^ 2 + x2 ^ 2 = 2)
    (H22 : b1 ^ 2 + d1 ^ 2 + c2 ^ 2 + d2 ^ 2 + y1 ^ 2 + y2 ^ 2 = 2)
    (H12 : a1 * b1 + e1 * d1 + a2 * c2 + b2 * d2 + x1 * y1 + x2 * y2 = 0)
    (Hz : x1 ^ 2 + y1 ^ 2 + (x2 ^ 2 + y2 ^ 2) ≤ 7.8 * d ^ 2)
    (Hc1 : 1 - 0.563 * d ≤ (a1 ^ 2 + b1 ^ 2 + (e1 ^ 2 + d1 ^ 2)) / 2)
    (Hc1' : (a1 ^ 2 + b1 ^ 2 + (e1 ^ 2 + d1 ^ 2)) / 2 ≤ 1 + 0.5 * d)
    (Hc2 : 1 - 0.563 * d ≤ (a2 ^ 2 + c2 ^ 2 + (b2 ^ 2 + d2 ^ 2)) / 2)
    (Hc2' : (a2 ^ 2 + c2 ^ 2 + (b2 ^ 2 + d2 ^ 2)) / 2 ≤ 1 + 0.5 * d)
    (Hr : |(a1 ^ 2 + b1 ^ 2 - (e1 ^ 2 + d1 ^ 2)) / 2| +
      |(a2 ^ 2 + c2 ^ 2 - (b2 ^ 2 + d2 ^ 2)) / 2| ≤ 2.064 * d)
    (Hr1 : |(a1 ^ 2 + b1 ^ 2 - (e1 ^ 2 + d1 ^ 2)) / 2| ≤ 1.563 * d)
    (Hr2 : |(a2 ^ 2 + c2 ^ 2 - (b2 ^ 2 + d2 ^ 2)) / 2| ≤ 1.563 * d)
    (Hs : 1.92 * d ≤ (a1 * e1 + b1 * d1) ^ 2 + (a2 * b2 + c2 * d2) ^ 2)
    (Hm : ((a1 ^ 2 + b1 ^ 2 - (e1 ^ 2 + d1 ^ 2)) / 2) ^ 2 + (a1 * e1 + b1 * d1) ^ 2 +
      (((a2 ^ 2 + c2 ^ 2 - (b2 ^ 2 + d2 ^ 2)) / 2) ^ 2 + (a2 * b2 + c2 * d2) ^ 2) ≤ 2.06 * d)
    (Hdet1 : 0 < a1 * d1 - e1 * b1) (Htr1 : 0 < a1 + d1) (Hdet2 : 0 < a2 * d2 - b2 * c2)
    (HU : |a2 + d2| ≤ c2 - b2) :
    (a1 + b2) ^ 2 + (b1 + d2) ^ 2 + ((e1 - a2) ^ 2 + (d1 - c2) ^ 2) < 4.6 * d := by
  have er : ((-b2) ^ 2 + (-d2) ^ 2 - (a2 ^ 2 + c2 ^ 2)) / 2 =
      -((a2 ^ 2 + c2 ^ 2 - (b2 ^ 2 + d2 ^ 2)) / 2) := by ring
  have hk := core a1 b1 e1 d1 (-b2) a2 (-d2) c2 x1 y1 x2 y2 d hd hd1 Hsym
    (by linarith only [H11]) (by linarith only [H22]) (by linarith only [H12]) Hz Hc1 Hc1'
    (by linarith only [Hc2]) (by linarith only [Hc2'])
    (by rw [er, abs_neg]; exact Hr) Hr1 (by rw [er, abs_neg]; exact Hr2) (by linarith only [Hs])
    (by rw [er]; linarith only [Hm]) Hdet1 Htr1 (by linarith only [Hdet2])
    (by rw [show -d2 - a2 = -(a2 + d2) by ring, abs_neg]; linarith only [HU])
  calc _ = (a1 - -b2) ^ 2 + (b1 - -d2) ^ 2 + ((e1 - a2) ^ 2 + (d1 - c2) ^ 2) := by ring
    _ < 4.6 * d := hk

/-- 第二层任选一个四分之一周转动，使核心估计适用。 -/
theorem core_any (a1 b1 e1 d1 a2 b2 c2 d2 x1 y1 x2 y2 d : ℝ) (hd : 0 < d) (hd1 : d ≤ 1 / 100)
    (Hsym : e1 = b1)
    (H11 : a1 ^ 2 + e1 ^ 2 + a2 ^ 2 + b2 ^ 2 + x1 ^ 2 + x2 ^ 2 = 2)
    (H22 : b1 ^ 2 + d1 ^ 2 + c2 ^ 2 + d2 ^ 2 + y1 ^ 2 + y2 ^ 2 = 2)
    (H12 : a1 * b1 + e1 * d1 + a2 * c2 + b2 * d2 + x1 * y1 + x2 * y2 = 0)
    (Hz : x1 ^ 2 + y1 ^ 2 + (x2 ^ 2 + y2 ^ 2) ≤ 7.8 * d ^ 2)
    (Hc1 : 1 - 0.563 * d ≤ (a1 ^ 2 + b1 ^ 2 + (e1 ^ 2 + d1 ^ 2)) / 2)
    (Hc1' : (a1 ^ 2 + b1 ^ 2 + (e1 ^ 2 + d1 ^ 2)) / 2 ≤ 1 + 0.5 * d)
    (Hc2 : 1 - 0.563 * d ≤ (a2 ^ 2 + c2 ^ 2 + (b2 ^ 2 + d2 ^ 2)) / 2)
    (Hc2' : (a2 ^ 2 + c2 ^ 2 + (b2 ^ 2 + d2 ^ 2)) / 2 ≤ 1 + 0.5 * d)
    (Hr : |(a1 ^ 2 + b1 ^ 2 - (e1 ^ 2 + d1 ^ 2)) / 2| +
      |(a2 ^ 2 + c2 ^ 2 - (b2 ^ 2 + d2 ^ 2)) / 2| ≤ 2.064 * d)
    (Hr1 : |(a1 ^ 2 + b1 ^ 2 - (e1 ^ 2 + d1 ^ 2)) / 2| ≤ 1.563 * d)
    (Hr2 : |(a2 ^ 2 + c2 ^ 2 - (b2 ^ 2 + d2 ^ 2)) / 2| ≤ 1.563 * d)
    (Hs : 1.92 * d ≤ (a1 * e1 + b1 * d1) ^ 2 + (a2 * b2 + c2 * d2) ^ 2)
    (Hm : ((a1 ^ 2 + b1 ^ 2 - (e1 ^ 2 + d1 ^ 2)) / 2) ^ 2 + (a1 * e1 + b1 * d1) ^ 2 +
      (((a2 ^ 2 + c2 ^ 2 - (b2 ^ 2 + d2 ^ 2)) / 2) ^ 2 + (a2 * b2 + c2 * d2) ^ 2) ≤ 2.06 * d)
    (Hdet1 : 0 < a1 * d1 - e1 * b1) (Htr1 : 0 < a1 + d1) (Hdet2 : 0 < a2 * d2 - b2 * c2) :
    (a1 - a2) ^ 2 + (b1 - c2) ^ 2 + ((e1 - b2) ^ 2 + (d1 - d2) ^ 2) < 4.6 * d ∨
    (a1 - b2) ^ 2 + (b1 - d2) ^ 2 + ((e1 + a2) ^ 2 + (d1 + c2) ^ 2) < 4.6 * d ∨
    (a1 + a2) ^ 2 + (b1 + c2) ^ 2 + ((e1 + b2) ^ 2 + (d1 + d2) ^ 2) < 4.6 * d ∨
    (a1 + b2) ^ 2 + (b1 + d2) ^ 2 + ((e1 - a2) ^ 2 + (d1 - c2) ^ 2) < 4.6 * d := by
  rcases le_total |c2 - b2| |a2 + d2| with h | h
  · rcases le_total 0 (a2 + d2) with hU | hU
    · left
      exact core a1 b1 e1 d1 a2 b2 c2 d2 x1 y1 x2 y2 d hd hd1 Hsym H11 H22 H12 Hz
        Hc1 Hc1' Hc2 Hc2' Hr Hr1 Hr2 Hs Hm Hdet1 Htr1 Hdet2
        (by rwa [abs_of_nonneg hU] at h)
    · right; right; left
      exact core_turn2 a1 b1 e1 d1 a2 b2 c2 d2 x1 y1 x2 y2 d hd hd1 Hsym H11 H22 H12 Hz
        Hc1 Hc1' Hc2 Hc2' Hr Hr1 Hr2 Hs Hm Hdet1 Htr1 Hdet2
        (by rwa [abs_of_nonpos hU] at h)
  · rcases le_total 0 (c2 - b2) with hV | hV
    · right; right; right
      exact core_turn3 a1 b1 e1 d1 a2 b2 c2 d2 x1 y1 x2 y2 d hd hd1 Hsym H11 H22 H12 Hz
        Hc1 Hc1' Hc2 Hc2' Hr Hr1 Hr2 Hs Hm Hdet1 Htr1 Hdet2
        (by rwa [abs_of_nonneg hV] at h)
    · right; left
      exact core_turn1 a1 b1 e1 d1 a2 b2 c2 d2 x1 y1 x2 y2 d hd hd1 Hsym H11 H22 H12 Hz
        Hc1 Hc1' Hc2 Hc2' Hr Hr1 Hr2 Hs Hm Hdet1 Htr1 Hdet2
        (by rw [abs_of_nonpos hV] at h; linarith only [h])

end Sphere.Work.M344
