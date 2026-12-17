import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# M344：两层长列投影的标量估计

记一层的三列平方长度为 `U, V, W`，轴向投影为 `b₀, b₁, b₂`，高度为 `h = 1 - d`。
长列水平投影的平方长度为 `U - b₀²/h`、`V - b₁²/h`，内积为 `-b₂ - b₀b₁/h`。
由列长之和、组内边的限制、M343 的界和竖直方向的二阶矩，得到 `core` 所需的
标量部分 `c*`、无迹部分 `(r, s)` 的估计。
-/

namespace Sphere.Work.M344

theorem qq_bound (q0 q1 d : ℝ) (h0 : 0 ≤ q0) (h1 : 0 ≤ q1) (hd : 0 < d) (hm : d ≤ 1 / 100)
    (hq : q0 + q1 ≤ 0.0244 * d) : q0 * q1 ≤ 0.0000015 * d := by
  have a1 : (q0 + q1) ^ 2 ≤ (0.0244 * d) ^ 2 := pow_le_pow_left₀ (by positivity) hq 2
  have a2 : d ^ 2 ≤ d / 100 := by nlinarith
  nlinarith [sq_nonneg (q0 - q1)]

theorem amgm_lo (b e : ℝ) : 0.999 * b ^ 2 - 999 * e ^ 2 ≤ (-b - e) ^ 2 := by
  nlinarith [sq_nonneg (b + 1000 * e)]

theorem amgm_hi (b e : ℝ) : (-b - e) ^ 2 ≤ 1.001 * b ^ 2 + 1001 * e ^ 2 := by
  nlinarith [sq_nonneg (b - 1000 * e)]

theorem sq_sum_le (r r' D : ℝ) (h : |r| + |r'| ≤ D) : r ^ 2 + r' ^ 2 ≤ D ^ 2 := by
  have hD : 0 ≤ |r| + |r'| := by positivity
  have := pow_le_pow_left₀ hD h 2
  nlinarith [sq_abs r, sq_abs r', abs_nonneg r, abs_nonneg r']

theorem scalar_bounds (h d U V W b0 b1 b2 U' V' W' b0' b1' b2' z1 z2 : ℝ) (hdh : d = 1 - h)
    (hd : 0 < d) (hm : d ≤ 1 / 100)
    (hs : U + V + W = 3 - h) (hs' : U' + V' + W' = 3 - h)
    (he0 : U + 2 * |b0| ≤ 2 - h) (he1 : V + 2 * |b1| ≤ 2 - h)
    (he0' : U' + 2 * |b0'| ≤ 2 - h) (he1' : V' + 2 * |b1'| ≤ 2 - h)
    (hW : W ≤ 2.1 * d) (hB : b0 ^ 2 + b1 ^ 2 ≤ 2.41 * d ^ 2)
    (hW' : W' ≤ 2.1 * d) (hB' : b0' ^ 2 + b1' ^ 2 ≤ 2.41 * d ^ 2)
    (hz : z1 + z2 ≤ 7.8 * d ^ 2) (hz1 : 0 ≤ z1) (hz2 : 0 ≤ z2)
    (hbeta : b0 ^ 2 + b1 ^ 2 + b2 ^ 2 + (b0' ^ 2 + b1' ^ 2 + b2' ^ 2) = 2 * d * h)
    (hzW : z1 = W - b2 ^ 2 / h) (hzW' : z2 = W' - b2' ^ 2 / h) :
    (1 - 0.563 * d ≤ (U - b0 ^ 2 / h + (V - b1 ^ 2 / h)) / 2 ∧
      (U - b0 ^ 2 / h + (V - b1 ^ 2 / h)) / 2 ≤ 1 + 0.5 * d) ∧
    (1 - 0.563 * d ≤ (U' - b0' ^ 2 / h + (V' - b1' ^ 2 / h)) / 2 ∧
      (U' - b0' ^ 2 / h + (V' - b1' ^ 2 / h)) / 2 ≤ 1 + 0.5 * d) ∧
    |(U - b0 ^ 2 / h - (V - b1 ^ 2 / h)) / 2| +
      |(U' - b0' ^ 2 / h - (V' - b1' ^ 2 / h)) / 2| ≤ 2.064 * d ∧
    |(U - b0 ^ 2 / h - (V - b1 ^ 2 / h)) / 2| ≤ 1.563 * d ∧
    |(U' - b0' ^ 2 / h - (V' - b1' ^ 2 / h)) / 2| ≤ 1.563 * d ∧
    1.92 * d ≤ (-b2 - b0 * b1 / h) ^ 2 + (-b2' - b0' * b1' / h) ^ 2 ∧
    ((U - b0 ^ 2 / h - (V - b1 ^ 2 / h)) / 2) ^ 2 + (-b2 - b0 * b1 / h) ^ 2 +
      (((U' - b0' ^ 2 / h - (V' - b1' ^ 2 / h)) / 2) ^ 2 + (-b2' - b0' * b1' / h) ^ 2) ≤
        2.06 * d := by
  have hp : 0 < h := by linarith only [hdh, hm]
  have hh : 0.99 ≤ h := by linarith only [hdh, hm]
  have hh1 : h ≤ 1 := by linarith only [hdh, hd]
  have hd2 : d ^ 2 ≤ d / 100 := by nlinarith only [hd, hm]
  have hU : U ≤ 1 + d := by linarith only [he0, hdh, abs_nonneg b0]
  have hV : V ≤ 1 + d := by linarith only [he1, hdh, abs_nonneg b1]
  have hU' : U' ≤ 1 + d := by linarith only [he0', hdh, abs_nonneg b0']
  have hV' : V' ≤ 1 + d := by linarith only [he1', hdh, abs_nonneg b1']
  have hdh' : 0.99 * d ≤ h * d := mul_le_mul_of_nonneg_right hh hd.le
  -- 轴向投影除以高度后的量
  have hqB : b0 ^ 2 / h + b1 ^ 2 / h ≤ 0.0244 * d := by
    rw [← add_div, div_le_iff₀ hp]; linarith only [hB, hd2, hdh', hd]
  have hqB' : b0' ^ 2 / h + b1' ^ 2 / h ≤ 0.0244 * d := by
    rw [← add_div, div_le_iff₀ hp]; linarith only [hB', hd2, hdh', hd]
  have hqsum : b0 ^ 2 / h + b1 ^ 2 / h + b2 ^ 2 / h +
      (b0' ^ 2 / h + b1' ^ 2 / h + b2' ^ 2 / h) = 2 * d := by
    field_simp; linarith only [hbeta]
  have he2 : (b0 * b1 / h) ^ 2 = b0 ^ 2 / h * (b1 ^ 2 / h) := by field_simp
  have he2' : (b0' * b1' / h) ^ 2 = b0' ^ 2 / h * (b1' ^ 2 / h) := by field_simp
  have hb2 : b2 ^ 2 = h * (b2 ^ 2 / h) := by field_simp
  have hb2' : b2' ^ 2 = h * (b2' ^ 2 / h) := by field_simp
  have q0n : 0 ≤ b0 ^ 2 / h := by positivity
  have q1n : 0 ≤ b1 ^ 2 / h := by positivity
  have q2n : 0 ≤ b2 ^ 2 / h := by positivity
  have q0n' : 0 ≤ b0' ^ 2 / h := by positivity
  have q1n' : 0 ≤ b1' ^ 2 / h := by positivity
  have q2n' : 0 ≤ b2' ^ 2 / h := by positivity
  generalize b0 ^ 2 / h = q0 at *
  generalize b1 ^ 2 / h = q1 at *
  generalize b2 ^ 2 / h = q2 at *
  generalize b0' ^ 2 / h = q0' at *
  generalize b1' ^ 2 / h = q1' at *
  generalize b2' ^ 2 / h = q2' at *
  generalize b0 * b1 / h = e at *
  generalize b0' * b1' / h = e' at *
  -- 无迹部分的第一个分量
  have hr : |(U - q0 - (V - q1)) / 2| ≤ (d + W + q0 + q1) / 2 := by
    rw [abs_le]; constructor <;> linarith only [hU, hV, hs, hdh, q0n, q1n]
  have hr' : |(U' - q0' - (V' - q1')) / 2| ≤ (d + W' + q0' + q1') / 2 := by
    rw [abs_le]; constructor <;> linarith only [hU', hV', hs', hdh, q0n', q1n']
  have hrr : |(U - q0 - (V - q1)) / 2| + |(U' - q0' - (V' - q1')) / 2| ≤ 2.039 * d := by
    linarith only [hr, hr', hzW, hzW', hqsum, hz, hd2]
  -- 无迹部分的第二个分量
  have hq01 := qq_bound q0 q1 d q0n q1n hd hm hqB
  have hq01' := qq_bound q0' q1' d q0n' q1n' hd hm hqB'
  have hq2 : 0.99 * (q2 + q2') ≤ h * (q2 + q2') :=
    mul_le_mul_of_nonneg_right hh (by linarith only [q2n, q2n'])
  have hq2' : h * (q2 + q2') ≤ 1 * (q2 + q2') :=
    mul_le_mul_of_nonneg_right hh1 (by linarith only [q2n, q2n'])
  refine ⟨⟨by linarith only [hs, hW, hqB, hdh, hd],
      by linarith only [hs, hzW, hz1, q2n, q0n, q1n, hdh]⟩,
    ⟨by linarith only [hs', hW', hqB', hdh, hd],
      by linarith only [hs', hzW', hz2, q2n', q0n', q1n', hdh]⟩,
    by linarith only [hrr, hd], by linarith only [hr, hW, hqB, hd],
    by linarith only [hr', hW', hqB', hd], ?_, ?_⟩
  · linarith only [amgm_lo b2 e, amgm_lo b2' e', hb2, hb2', he2, he2', hq2, hqsum, hqB, hqB',
      hq01, hq01', hd]
  · linarith only [sq_sum_le _ _ _ hrr, amgm_hi b2 e, amgm_hi b2' e', hb2, hb2', he2, he2',
      hq2', hqsum, q0n, q1n, q0n', q1n', hq01, hq01', hd2, hd]

end Sphere.Work.M344
