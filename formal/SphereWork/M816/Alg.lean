import SphereWork.M816.Spec

/-!
# M816：三个内积互异时的矛盾

`(1, 1, 1)`、`G` 与行列式梯度 `d` 都与非零切向量 `T` 正交，因此三者线性相关：
`G₁(d₂ - d₃) + G₂(d₃ - d₁) + G₃(d₁ - d₂) = 0`。代入 `dₖ = 2uᵢuⱼ - 2r²uₖ` 得
`Q = Σ Gₖ (r² + uₖ)(uᵢ - uⱼ) = 0`（循环和）。另一方面 `G` 在相关区间上严格递增且凸，
`r² + uₖ ≥ 0`，三个 `uₖ` 互异时 `Q ≠ 0`（排序后由割线不等式直接看出），矛盾。
这一步改写了原文中比较相邻割线斜率的论证。
-/

noncomputable section

namespace Sphere.Work.M816

theorem det_zero {G1 G2 G3 d1 d2 d3 T1 T2 T3 : ℝ} (hA : G1 * T1 + G2 * T2 + G3 * T3 = 0)
    (hB : T1 + T2 + T3 = 0) (hC : d1 * T1 + d2 * T2 + d3 * T3 = 0) (hT : T3 ≠ 0) :
    G1 * (d2 - d3) + G2 * (d3 - d1) + G3 * (d1 - d2) = 0 := by
  have h : (G1 * (d2 - d3) + G2 * (d3 - d1) + G3 * (d1 - d2)) * T3 = 0 := by
    linear_combination (d1 - d2) * hA + (G1 * d2 - G2 * d1) * hB + (G2 - G1) * hC
  rcases mul_eq_zero.mp h with h | h
  · exact h
  · exact absurd h hT

/-- 循环和 `Q`。 -/
def Qv (G : ℝ → ℝ) (r2 u1 u2 u3 : ℝ) : ℝ :=
  G u1 * (r2 + u1) * (u2 - u3) + G u2 * (r2 + u2) * (u3 - u1) + G u3 * (r2 + u3) * (u1 - u2)

theorem D_eq_Q (G : ℝ → ℝ) (r2 u1 u2 u3 : ℝ) :
    G u1 * ((2 * u1 * u3 - 2 * r2 * u2) - (2 * u1 * u2 - 2 * r2 * u3)) +
      G u2 * ((2 * u1 * u2 - 2 * r2 * u3) - (2 * u2 * u3 - 2 * r2 * u1)) +
      G u3 * ((2 * u2 * u3 - 2 * r2 * u1) - (2 * u1 * u3 - 2 * r2 * u2)) =
      -2 * Qv G r2 u1 u2 u3 := by
  unfold Qv; ring

theorem Qv_neg {G : ℝ → ℝ} {r2 u1 u2 u3 : ℝ} (h12 : u1 < u2) (h23 : u2 < u3)
    (hw : 0 ≤ r2 + u1) (hconv : (u3 - u1) * G u2 ≤ (u3 - u2) * G u1 + (u2 - u1) * G u3)
    (hmono : G u2 < G u3) : Qv G r2 u1 u2 u3 < 0 := by
  unfold Qv
  nlinarith [mul_nonneg hw (sub_nonneg.2 hconv),
    mul_pos (mul_pos (sub_pos.2 h12) (sub_pos.2 (h12.trans h23))) (sub_pos.2 hmono)]

/-- `G(v) = 2 g(2v - κ) + g(v + h²) + g(v - h²)` 在三点上的凸性与单调性。 -/
theorem G_props {g : ℝ → ℝ} (hmono : StrictMonoOn g (Set.Iio 1))
    (hconv : ConvexOn ℝ (Set.Iio 1) g) {κ h2 : ℝ} (hh : 0 ≤ h2) {a b c : ℝ} (hab : a < b)
    (hbc : b < c) (hc1 : 2 * c - κ < 1) (hc2 : c + h2 < 1) :
    (c - a) * (2 * g (2 * b - κ) + g (b + h2) + g (b - h2)) ≤
        (c - b) * (2 * g (2 * a - κ) + g (a + h2) + g (a - h2)) +
          (b - a) * (2 * g (2 * c - κ) + g (c + h2) + g (c - h2)) ∧
      2 * g (2 * b - κ) + g (b + h2) + g (b - h2) <
        2 * g (2 * c - κ) + g (c + h2) + g (c - h2) := by
  have c1 := conv3 hconv (show 2 * a - κ < 2 * b - κ by linarith)
    (show 2 * b - κ < 2 * c - κ by linarith) hc1
  have c2 := conv3 hconv (show a + h2 < b + h2 by linarith) (show b + h2 < c + h2 by linarith)
    hc2
  have c3 := conv3 hconv (show a - h2 < b - h2 by linarith) (show b - h2 < c - h2 by linarith)
    (by linarith)
  have m1 : g (2 * b - κ) < g (2 * c - κ) :=
    hmono (show 2 * b - κ ∈ Set.Iio (1 : ℝ) by simp only [Set.mem_Iio]; linarith)
      (show 2 * c - κ ∈ Set.Iio (1 : ℝ) from hc1) (by linarith)
  have m2 : g (b + h2) < g (c + h2) :=
    hmono (show b + h2 ∈ Set.Iio (1 : ℝ) by simp only [Set.mem_Iio]; linarith)
      (show c + h2 ∈ Set.Iio (1 : ℝ) from hc2) (by linarith)
  have m3 : g (b - h2) < g (c - h2) :=
    hmono (show b - h2 ∈ Set.Iio (1 : ℝ) by simp only [Set.mem_Iio]; linarith)
      (show c - h2 ∈ Set.Iio (1 : ℝ) by simp only [Set.mem_Iio]; linarith) (by linarith)
  refine ⟨?_, by linarith⟩
  have e1 : 2 * c - κ - (2 * a - κ) = 2 * (c - a) := by ring
  have e2 : 2 * c - κ - (2 * b - κ) = 2 * (c - b) := by ring
  have e3 : 2 * b - κ - (2 * a - κ) = 2 * (b - a) := by ring
  rw [e1, e2, e3] at c1
  have c2' : (c - a) * g (b + h2) ≤ (c - b) * g (a + h2) + (b - a) * g (c + h2) := by
    have f1 : c + h2 - (a + h2) = c - a := by ring
    have f2 : c + h2 - (b + h2) = c - b := by ring
    have f3 : b + h2 - (a + h2) = b - a := by ring
    rw [f1, f2, f3] at c2; exact c2
  have c3' : (c - a) * g (b - h2) ≤ (c - b) * g (a - h2) + (b - a) * g (c - h2) := by
    have f1 : c - h2 - (a - h2) = c - a := by ring
    have f2 : c - h2 - (b - h2) = c - b := by ring
    have f3 : b - h2 - (a - h2) = b - a := by ring
    rw [f1, f2, f3] at c3; exact c3
  nlinarith [c1, c2', c3']

theorem Qv_swap12 (G : ℝ → ℝ) (r2 u1 u2 u3 : ℝ) : Qv G r2 u2 u1 u3 = -Qv G r2 u1 u2 u3 := by
  unfold Qv; ring

theorem Qv_swap23 (G : ℝ → ℝ) (r2 u1 u2 u3 : ℝ) : Qv G r2 u1 u3 u2 = -Qv G r2 u1 u2 u3 := by
  unfold Qv; ring

theorem Qv_swap13 (G : ℝ → ℝ) (r2 u1 u2 u3 : ℝ) : Qv G r2 u3 u2 u1 = -Qv G r2 u1 u2 u3 := by
  unfold Qv; ring

theorem Qv_cyc (G : ℝ → ℝ) (r2 u1 u2 u3 : ℝ) : Qv G r2 u2 u3 u1 = Qv G r2 u1 u2 u3 := by
  unfold Qv; ring

/-- 三个互异的内积给出 `Q ≠ 0`。 -/
theorem Qv_ne {g : ℝ → ℝ} (hmono : StrictMonoOn g (Set.Iio 1))
    (hconv : ConvexOn ℝ (Set.Iio 1) g) {κ h2 r2 u1 u2 u3 : ℝ} (hh : 0 ≤ h2)
    (b1 : 2 * u1 - κ < 1) (b2 : 2 * u2 - κ < 1) (b3 : 2 * u3 - κ < 1)
    (c1 : u1 + h2 < 1) (c2 : u2 + h2 < 1) (c3 : u3 + h2 < 1)
    (w1 : 0 ≤ r2 + u1) (w2 : 0 ≤ r2 + u2) (w3 : 0 ≤ r2 + u3)
    (d12 : u1 ≠ u2) (d13 : u1 ≠ u3) (d23 : u2 ≠ u3) :
    Qv (fun v => 2 * g (2 * v - κ) + g (v + h2) + g (v - h2)) r2 u1 u2 u3 ≠ 0 := by
  set G : ℝ → ℝ := fun v => 2 * g (2 * v - κ) + g (v + h2) + g (v - h2) with hG
  have P : ∀ a b c : ℝ, a < b → b < c → 2 * c - κ < 1 → c + h2 < 1 → 0 ≤ r2 + a →
      Qv G r2 a b c < 0 := fun a b c hab hbc hc1 hc2 hw =>
    Qv_neg hab hbc hw (G_props hmono hconv hh hab hbc hc1 hc2).1
      (G_props hmono hconv hh hab hbc hc1 hc2).2
  rcases lt_or_gt_of_ne d12 with h12 | h12 <;> rcases lt_or_gt_of_ne d13 with h13 | h13 <;>
    rcases lt_or_gt_of_ne d23 with h23 | h23
  · exact (P u1 u2 u3 h12 h23 b3 c3 w1).ne
  · have := P u1 u3 u2 h13 h23 b2 c2 w1
    rw [Qv_swap23] at this; exact (by linarith : (0 : ℝ) < Qv G r2 u1 u2 u3).ne'
  · exact absurd (h12.trans h23) (not_lt.mpr h13.le)
  · have := P u3 u1 u2 h13 h12 b2 c2 w3
    rw [Qv_cyc, Qv_cyc] at this; exact this.ne
  · have := P u2 u1 u3 h12 h13 b3 c3 w2
    rw [Qv_swap12] at this; exact (by linarith : (0 : ℝ) < Qv G r2 u1 u2 u3).ne'
  · exact absurd (h12.trans h13) (not_lt.mpr h23.le)
  · have := P u2 u3 u1 h23 h13 b1 c1 w2
    rw [Qv_cyc] at this; exact this.ne
  · have := P u3 u2 u1 h23 h12 b1 c1 w3
    rw [Qv_swap13] at this; exact (by linarith : (0 : ℝ) < Qv G r2 u1 u2 u3).ne'

end Sphere.Work.M816
