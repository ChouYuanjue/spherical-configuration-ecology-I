import SphereWork.M344.Core

/-!
# M344：水平平面中的归一化

在水平平面任取一组标准正交坐标。两层长列的坐标分别为 `f₀, f₁` 与 `g₀, g₁`，
短列为 `f₂, g₂`。先按行列式的符号给 `f₁`、`g₁` 定号，再把坐标旋转到使第一层
矩阵对称正定的位置，最后由 `core_any` 选出第二层的四分之一周转动。
结果写成两长列之间的一个带符号置换。
-/

namespace Sphere.Work.M344

theorem rot_sq (α β x y : ℝ) (h : α ^ 2 + β ^ 2 = 1) :
    (α * x + β * y) ^ 2 + (-β * x + α * y) ^ 2 = x ^ 2 + y ^ 2 := by
  linear_combination (x ^ 2 + y ^ 2) * h

theorem rot_dot (α β x y x' y' : ℝ) (h : α ^ 2 + β ^ 2 = 1) :
    (α * x + β * y) * (α * x' + β * y') + (-β * x + α * y) * (-β * x' + α * y') =
      x * x' + y * y' := by
  linear_combination (x * x' + y * y') * h

theorem rot_det (α β x y x' y' : ℝ) (h : α ^ 2 + β ^ 2 = 1) :
    (α * x + β * y) * (-β * x' + α * y') - (α * x' + β * y') * (-β * x + α * y) =
      x * y' - x' * y := by
  linear_combination (x * y' - x' * y) * h

/-- 行列式为正时，旋转坐标使第一层矩阵对称正定，再应用 `core_any`。 -/
theorem plane_step (A0 C0 A1 C1 A2 C2 B0 D0 B1 D1 B2 D2 d : ℝ) (hd : 0 < d)
    (hd1 : d ≤ 1 / 100)
    (P11 : A0 ^ 2 + A1 ^ 2 + B0 ^ 2 + B1 ^ 2 + A2 ^ 2 + B2 ^ 2 = 2)
    (P22 : C0 ^ 2 + C1 ^ 2 + D0 ^ 2 + D1 ^ 2 + C2 ^ 2 + D2 ^ 2 = 2)
    (P12 : A0 * C0 + A1 * C1 + B0 * D0 + B1 * D1 + A2 * C2 + B2 * D2 = 0)
    (Hz : A2 ^ 2 + C2 ^ 2 + (B2 ^ 2 + D2 ^ 2) ≤ 7.8 * d ^ 2)
    (Hc1 : 1 - 0.563 * d ≤ (A0 ^ 2 + C0 ^ 2 + (A1 ^ 2 + C1 ^ 2)) / 2)
    (Hc1' : (A0 ^ 2 + C0 ^ 2 + (A1 ^ 2 + C1 ^ 2)) / 2 ≤ 1 + 0.5 * d)
    (Hc2 : 1 - 0.563 * d ≤ (B0 ^ 2 + D0 ^ 2 + (B1 ^ 2 + D1 ^ 2)) / 2)
    (Hc2' : (B0 ^ 2 + D0 ^ 2 + (B1 ^ 2 + D1 ^ 2)) / 2 ≤ 1 + 0.5 * d)
    (Hr : |(A0 ^ 2 + C0 ^ 2 - (A1 ^ 2 + C1 ^ 2)) / 2| +
      |(B0 ^ 2 + D0 ^ 2 - (B1 ^ 2 + D1 ^ 2)) / 2| ≤ 2.064 * d)
    (Hr1 : |(A0 ^ 2 + C0 ^ 2 - (A1 ^ 2 + C1 ^ 2)) / 2| ≤ 1.563 * d)
    (Hr2 : |(B0 ^ 2 + D0 ^ 2 - (B1 ^ 2 + D1 ^ 2)) / 2| ≤ 1.563 * d)
    (Hs : 1.92 * d ≤ (A0 * A1 + C0 * C1) ^ 2 + (B0 * B1 + D0 * D1) ^ 2)
    (Hm : ((A0 ^ 2 + C0 ^ 2 - (A1 ^ 2 + C1 ^ 2)) / 2) ^ 2 + (A0 * A1 + C0 * C1) ^ 2 +
      (((B0 ^ 2 + D0 ^ 2 - (B1 ^ 2 + D1 ^ 2)) / 2) ^ 2 + (B0 * B1 + D0 * D1) ^ 2) ≤ 2.06 * d)
    (Hdet1 : 0 < A0 * C1 - A1 * C0) (Hdet2 : 0 < B0 * D1 - B1 * D0) :
    (A0 - B0) ^ 2 + (C0 - D0) ^ 2 + ((A1 - B1) ^ 2 + (C1 - D1) ^ 2) < 4.6 * d ∨
    (A0 - B1) ^ 2 + (C0 - D1) ^ 2 + ((A1 + B0) ^ 2 + (C1 + D0) ^ 2) < 4.6 * d ∨
    (A0 + B0) ^ 2 + (C0 + D0) ^ 2 + ((A1 + B1) ^ 2 + (C1 + D1) ^ 2) < 4.6 * d ∨
    (A0 + B1) ^ 2 + (C0 + D1) ^ 2 + ((A1 - B0) ^ 2 + (C1 - D0) ^ 2) < 4.6 * d := by
  have hz : 0 < (A0 + C1) ^ 2 + (C0 - A1) ^ 2 := by
    nlinarith [sq_nonneg (A0 - C1), sq_nonneg (C0 + A1)]
  obtain ⟨ρ, hρdef⟩ : ∃ ρ, Real.sqrt ((A0 + C1) ^ 2 + (C0 - A1) ^ 2) = ρ := ⟨_, rfl⟩
  have hρ2 : ρ ^ 2 = (A0 + C1) ^ 2 + (C0 - A1) ^ 2 := by
    rw [← hρdef]; exact Real.sq_sqrt hz.le
  have hρ0 : 0 < ρ := by rw [← hρdef]; exact Real.sqrt_pos.mpr hz
  obtain ⟨α, hα⟩ : ∃ α, (A0 + C1) / ρ = α := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β, (C0 - A1) / ρ = β := ⟨_, rfl⟩
  have hαρ : α * ρ = A0 + C1 := by rw [← hα]; field_simp
  have hβρ : β * ρ = C0 - A1 := by rw [← hβ]; field_simp
  have hαβ : α ^ 2 + β ^ 2 = 1 := by
    rw [← hα, ← hβ, div_pow, div_pow, ← add_div, ← hρ2]
    exact div_self (pow_ne_zero 2 hρ0.ne')
  -- 新坐标下第一层矩阵对称，迹为 `ρ`
  have Hsym : α * A1 + β * C1 = -β * A0 + α * C0 := by
    have h0 : (α * A1 + β * C1 - (-β * A0 + α * C0)) * ρ = 0 := by
      linear_combination (A1 - C0) * hαρ + (C1 + A0) * hβρ
    have := (mul_eq_zero.mp h0).resolve_right hρ0.ne'
    linarith
  have Htr1 : 0 < α * A0 + β * C0 + (-β * A1 + α * C1) := by
    have h0 : (α * A0 + β * C0 + (-β * A1 + α * C1)) * ρ = ρ * ρ := by
      linear_combination (A0 + C1) * hαρ + (C0 - A1) * hβρ - hρ2
    have := mul_right_cancel₀ hρ0.ne' h0
    linarith
  have key := core_any (α * A0 + β * C0) (-β * A0 + α * C0) (α * A1 + β * C1)
    (-β * A1 + α * C1) (α * B0 + β * D0) (α * B1 + β * D1) (-β * B0 + α * D0)
    (-β * B1 + α * D1) (α * A2 + β * C2) (-β * A2 + α * C2) (α * B2 + β * D2)
    (-β * B2 + α * D2) d hd hd1 Hsym
    (by linear_combination α ^ 2 * P11 + 2 * α * β * P12 + β ^ 2 * P22 + 2 * hαβ)
    (by linear_combination β ^ 2 * P11 - 2 * α * β * P12 + α ^ 2 * P22 + 2 * hαβ)
    (by linear_combination -α * β * P11 + (α ^ 2 - β ^ 2) * P12 + α * β * P22)
    (by rw [rot_sq α β A2 C2 hαβ, rot_sq α β B2 D2 hαβ]; exact Hz)
    (by rw [rot_sq α β A0 C0 hαβ, rot_sq α β A1 C1 hαβ]; exact Hc1)
    (by rw [rot_sq α β A0 C0 hαβ, rot_sq α β A1 C1 hαβ]; exact Hc1')
    (by rw [rot_sq α β B0 D0 hαβ, rot_sq α β B1 D1 hαβ]; exact Hc2)
    (by rw [rot_sq α β B0 D0 hαβ, rot_sq α β B1 D1 hαβ]; exact Hc2')
    (by
      rw [rot_sq α β A0 C0 hαβ, rot_sq α β A1 C1 hαβ, rot_sq α β B0 D0 hαβ,
        rot_sq α β B1 D1 hαβ]
      exact Hr)
    (by rw [rot_sq α β A0 C0 hαβ, rot_sq α β A1 C1 hαβ]; exact Hr1)
    (by rw [rot_sq α β B0 D0 hαβ, rot_sq α β B1 D1 hαβ]; exact Hr2)
    (by rw [rot_dot α β A0 C0 A1 C1 hαβ, rot_dot α β B0 D0 B1 D1 hαβ]; exact Hs)
    (by
      rw [rot_sq α β A0 C0 hαβ, rot_sq α β A1 C1 hαβ, rot_sq α β B0 D0 hαβ,
        rot_sq α β B1 D1 hαβ, rot_dot α β A0 C0 A1 C1 hαβ, rot_dot α β B0 D0 B1 D1 hαβ]
      exact Hm)
    (by rw [rot_det α β A0 C0 A1 C1 hαβ]; exact Hdet1) Htr1
    (by rw [rot_det α β B0 D0 B1 D1 hαβ]; exact Hdet2)
  -- 距离与坐标旋转无关
  rcases key with h | h | h | h
  · left
    linear_combination h - ((A0 - B0) ^ 2 + (C0 - D0) ^ 2 + ((A1 - B1) ^ 2 + (C1 - D1) ^ 2)) * hαβ
  · right; left
    linear_combination h - ((A0 - B1) ^ 2 + (C0 - D1) ^ 2 + ((A1 + B0) ^ 2 + (C1 + D0) ^ 2)) * hαβ
  · right; right; left
    linear_combination h - ((A0 + B0) ^ 2 + (C0 + D0) ^ 2 + ((A1 + B1) ^ 2 + (C1 + D1) ^ 2)) * hαβ
  · right; right; right
    linear_combination h - ((A0 + B1) ^ 2 + (C0 + D1) ^ 2 + ((A1 - B0) ^ 2 + (C1 - D0) ^ 2)) * hαβ

theorem sign_mul {a b : ℝ} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
    a * b = 1 ∨ a * b = -1 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> norm_num

theorem sign_neg {a : ℝ} (ha : a = 1 ∨ a = -1) : -a = 1 ∨ -a = -1 := by
  rcases ha with rfl | rfl <;> norm_num

/-- 标量部分接近一而无迹部分很小时，`2 × 2` 矩阵的行列式不为零。 -/
theorem det_ne (cs m d : ℝ) (hd : 0 < d) (hd1 : d ≤ 1 / 100) (hc : 1 - 0.563 * d ≤ cs)
    (hm : m ≤ 2.06 * d) : 0 < cs ^ 2 - m := by
  nlinarith

/-- 平面中的匹配：存在两长列之间的带符号置换，使匹配列的距离平方和小于 `4.6 d`。 -/
theorem plane_match (fA fC gA gC : Fin 2 → ℝ) (A2 C2 B2 D2 d : ℝ) (hd : 0 < d)
    (hd1 : d ≤ 1 / 100)
    (P11 : fA 0 ^ 2 + fA 1 ^ 2 + gA 0 ^ 2 + gA 1 ^ 2 + A2 ^ 2 + B2 ^ 2 = 2)
    (P22 : fC 0 ^ 2 + fC 1 ^ 2 + gC 0 ^ 2 + gC 1 ^ 2 + C2 ^ 2 + D2 ^ 2 = 2)
    (P12 : fA 0 * fC 0 + fA 1 * fC 1 + gA 0 * gC 0 + gA 1 * gC 1 + A2 * C2 + B2 * D2 = 0)
    (Hz : A2 ^ 2 + C2 ^ 2 + (B2 ^ 2 + D2 ^ 2) ≤ 7.8 * d ^ 2)
    (Hc1 : 1 - 0.563 * d ≤ (fA 0 ^ 2 + fC 0 ^ 2 + (fA 1 ^ 2 + fC 1 ^ 2)) / 2)
    (Hc1' : (fA 0 ^ 2 + fC 0 ^ 2 + (fA 1 ^ 2 + fC 1 ^ 2)) / 2 ≤ 1 + 0.5 * d)
    (Hc2 : 1 - 0.563 * d ≤ (gA 0 ^ 2 + gC 0 ^ 2 + (gA 1 ^ 2 + gC 1 ^ 2)) / 2)
    (Hc2' : (gA 0 ^ 2 + gC 0 ^ 2 + (gA 1 ^ 2 + gC 1 ^ 2)) / 2 ≤ 1 + 0.5 * d)
    (Hr : |(fA 0 ^ 2 + fC 0 ^ 2 - (fA 1 ^ 2 + fC 1 ^ 2)) / 2| +
      |(gA 0 ^ 2 + gC 0 ^ 2 - (gA 1 ^ 2 + gC 1 ^ 2)) / 2| ≤ 2.064 * d)
    (Hr1 : |(fA 0 ^ 2 + fC 0 ^ 2 - (fA 1 ^ 2 + fC 1 ^ 2)) / 2| ≤ 1.563 * d)
    (Hr2 : |(gA 0 ^ 2 + gC 0 ^ 2 - (gA 1 ^ 2 + gC 1 ^ 2)) / 2| ≤ 1.563 * d)
    (Hs : 1.92 * d ≤ (fA 0 * fA 1 + fC 0 * fC 1) ^ 2 + (gA 0 * gA 1 + gC 0 * gC 1) ^ 2)
    (Hm : ((fA 0 ^ 2 + fC 0 ^ 2 - (fA 1 ^ 2 + fC 1 ^ 2)) / 2) ^ 2 +
      (fA 0 * fA 1 + fC 0 * fC 1) ^ 2 + (((gA 0 ^ 2 + gC 0 ^ 2 - (gA 1 ^ 2 + gC 1 ^ 2)) / 2) ^ 2 +
        (gA 0 * gA 1 + gC 0 * gC 1) ^ 2) ≤ 2.06 * d) :
    ∃ (π : Equiv.Perm (Fin 2)) (s : Fin 2 → ℝ), (∀ i, s i = 1 ∨ s i = -1) ∧
      ∑ i : Fin 2, ((fA i - s i * gA (π i)) ^ 2 + (fC i - s i * gC (π i)) ^ 2) < 4.6 * d := by
  -- 两层的行列式都不为零
  have hdet1 : fA 0 * fC 1 - fA 1 * fC 0 ≠ 0 := by
    intro h0
    have e : (fA 0 * fC 1 - fA 1 * fC 0) ^ 2 =
        ((fA 0 ^ 2 + fC 0 ^ 2 + (fA 1 ^ 2 + fC 1 ^ 2)) / 2) ^ 2 -
          (((fA 0 ^ 2 + fC 0 ^ 2 - (fA 1 ^ 2 + fC 1 ^ 2)) / 2) ^ 2 +
            (fA 0 * fA 1 + fC 0 * fC 1) ^ 2) := by ring
    have hm1 : ((fA 0 ^ 2 + fC 0 ^ 2 - (fA 1 ^ 2 + fC 1 ^ 2)) / 2) ^ 2 +
        (fA 0 * fA 1 + fC 0 * fC 1) ^ 2 ≤ 2.06 * d := by
      linarith only [Hm, sq_nonneg ((gA 0 ^ 2 + gC 0 ^ 2 - (gA 1 ^ 2 + gC 1 ^ 2)) / 2),
        sq_nonneg (gA 0 * gA 1 + gC 0 * gC 1)]
    have := det_ne _ _ d hd hd1 Hc1 hm1
    rw [h0] at e
    linarith only [e, this]
  have hdet2 : gA 0 * gC 1 - gA 1 * gC 0 ≠ 0 := by
    intro h0
    have e : (gA 0 * gC 1 - gA 1 * gC 0) ^ 2 =
        ((gA 0 ^ 2 + gC 0 ^ 2 + (gA 1 ^ 2 + gC 1 ^ 2)) / 2) ^ 2 -
          (((gA 0 ^ 2 + gC 0 ^ 2 - (gA 1 ^ 2 + gC 1 ^ 2)) / 2) ^ 2 +
            (gA 0 * gA 1 + gC 0 * gC 1) ^ 2) := by ring
    have hm2 : ((gA 0 ^ 2 + gC 0 ^ 2 - (gA 1 ^ 2 + gC 1 ^ 2)) / 2) ^ 2 +
        (gA 0 * gA 1 + gC 0 * gC 1) ^ 2 ≤ 2.06 * d := by
      linarith only [Hm, sq_nonneg ((fA 0 ^ 2 + fC 0 ^ 2 - (fA 1 ^ 2 + fC 1 ^ 2)) / 2),
        sq_nonneg (fA 0 * fA 1 + fC 0 * fC 1)]
    have := det_ne _ _ d hd hd1 Hc2 hm2
    rw [h0] at e
    linarith only [e, this]
  -- 给第二列定号，使两行列式为正
  obtain ⟨ε1, hε1, hD1⟩ : ∃ ε1 : ℝ, (ε1 = 1 ∨ ε1 = -1) ∧
      0 < fA 0 * (ε1 * fC 1) - ε1 * fA 1 * fC 0 := by
    rcases lt_or_gt_of_ne hdet1 with h | h
    · exact ⟨-1, Or.inr rfl, by linarith only [h]⟩
    · exact ⟨1, Or.inl rfl, by linarith only [h]⟩
  obtain ⟨ε2, hε2, hD2⟩ : ∃ ε2 : ℝ, (ε2 = 1 ∨ ε2 = -1) ∧
      0 < gA 0 * (ε2 * gC 1) - ε2 * gA 1 * gC 0 := by
    rcases lt_or_gt_of_ne hdet2 with h | h
    · exact ⟨-1, Or.inr rfl, by linarith only [h]⟩
    · exact ⟨1, Or.inl rfl, by linarith only [h]⟩
  have hε1sq : ε1 ^ 2 = 1 := by rcases hε1 with rfl | rfl <;> norm_num
  have hε2sq : ε2 ^ 2 = 1 := by rcases hε2 with rfl | rfl <;> norm_num
  have e1 : (ε1 * fA 1) ^ 2 + (ε1 * fC 1) ^ 2 = fA 1 ^ 2 + fC 1 ^ 2 := by
    linear_combination (fA 1 ^ 2 + fC 1 ^ 2) * hε1sq
  have e2 : (ε2 * gA 1) ^ 2 + (ε2 * gC 1) ^ 2 = gA 1 ^ 2 + gC 1 ^ 2 := by
    linear_combination (gA 1 ^ 2 + gC 1 ^ 2) * hε2sq
  have e3 : (fA 0 * (ε1 * fA 1) + fC 0 * (ε1 * fC 1)) ^ 2 = (fA 0 * fA 1 + fC 0 * fC 1) ^ 2 := by
    linear_combination (fA 0 * fA 1 + fC 0 * fC 1) ^ 2 * hε1sq
  have e4 : (gA 0 * (ε2 * gA 1) + gC 0 * (ε2 * gC 1)) ^ 2 = (gA 0 * gA 1 + gC 0 * gC 1) ^ 2 := by
    linear_combination (gA 0 * gA 1 + gC 0 * gC 1) ^ 2 * hε2sq
  have key := plane_step (fA 0) (fC 0) (ε1 * fA 1) (ε1 * fC 1) A2 C2 (gA 0) (gC 0)
    (ε2 * gA 1) (ε2 * gC 1) B2 D2 d hd hd1
    (by linear_combination P11 + fA 1 ^ 2 * hε1sq + gA 1 ^ 2 * hε2sq)
    (by linear_combination P22 + fC 1 ^ 2 * hε1sq + gC 1 ^ 2 * hε2sq)
    (by linear_combination P12 + fA 1 * fC 1 * hε1sq + gA 1 * gC 1 * hε2sq) Hz
    (by rw [e1]; exact Hc1) (by rw [e1]; exact Hc1') (by rw [e2]; exact Hc2)
    (by rw [e2]; exact Hc2') (by rw [e1, e2]; exact Hr) (by rw [e1]; exact Hr1)
    (by rw [e2]; exact Hr2) (by rw [e3, e4]; exact Hs) (by rw [e1, e2, e3, e4]; exact Hm) hD1 hD2
  rcases key with h | h | h | h
  · refine ⟨1, ![1, ε1 * ε2], Fin.forall_fin_two.mpr ⟨Or.inl rfl, sign_mul hε1 hε2⟩, ?_⟩
    simp only [Fin.sum_univ_two, Equiv.Perm.one_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    linear_combination h + (-fA 1 ^ 2 + ε2 ^ 2 * gA 1 ^ 2 - fC 1 ^ 2 + ε2 ^ 2 * gC 1 ^ 2) * hε1sq
  · refine ⟨Equiv.swap 0 1, ![ε2, -ε1], Fin.forall_fin_two.mpr ⟨hε2, sign_neg hε1⟩, ?_⟩
    simp only [Fin.sum_univ_two, Equiv.swap_apply_left, Equiv.swap_apply_right,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination h + (-fA 1 ^ 2 + gA 0 ^ 2 - fC 1 ^ 2 + gC 0 ^ 2) * hε1sq
  · refine ⟨1, ![-1, -(ε1 * ε2)], Fin.forall_fin_two.mpr ⟨Or.inr rfl,
      sign_neg (sign_mul hε1 hε2)⟩, ?_⟩
    simp only [Fin.sum_univ_two, Equiv.Perm.one_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    linear_combination h + (-fA 1 ^ 2 + ε2 ^ 2 * gA 1 ^ 2 - fC 1 ^ 2 + ε2 ^ 2 * gC 1 ^ 2) * hε1sq
  · refine ⟨Equiv.swap 0 1, ![-ε2, ε1], Fin.forall_fin_two.mpr ⟨sign_neg hε2, hε1⟩, ?_⟩
    simp only [Fin.sum_univ_two, Equiv.swap_apply_left, Equiv.swap_apply_right,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination h + (-fA 1 ^ 2 + gA 0 ^ 2 - fC 1 ^ 2 + gC 0 ^ 2) * hε1sq

end Sphere.Work.M344
