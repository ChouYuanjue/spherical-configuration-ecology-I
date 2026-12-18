import SphereTasks.Part8AB
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# M811：设计弧本身

`designArc v` 的固定点为 `(1,0,0)`，三对镜像点的水平投影为
`((-1 + √14 cos a_j)/6, √7 sin a_j / 3)`，其中 `a_j = π + 2 arctan v + 2πj/3`。
第 `j` 对的单位向量 `(cos a_j, sin a_j)` 是第零对转过 `j` 个三分之一圈。
投影严格落在单位圆盘内，所以高度为正实数；七点两两不同且构成二设计；
`v = 0` 时与 `reference7` 只差标号置换。
-/

noncomputable section
open scoped RealInnerProductSpace
open Real

namespace Sphere.Work.M815.V811
open Sphere Sphere.Tasks

/-! ## 坐标 -/

theorem xyz_apply0 (a b c : ℝ) : xyz a b c 0 = a := rfl
theorem xyz_apply1 (a b c : ℝ) : xyz a b c 1 = b := rfl
theorem xyz_apply2 (a b c : ℝ) : xyz a b c 2 = c := rfl

theorem ext3 {x y : E} (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2) : x = y := by
  apply PiLp.ext; intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

theorem ip (x y : E) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_succ, add_assoc, mul_comm]

theorem norm_sq_coord (x : E) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ip]; ring

theorem unit_of_coord {x : E} (h : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1) : ‖x‖ = 1 := by
  have h2 : ‖x‖ ^ 2 = 1 ^ 2 := by rw [norm_sq_coord, h]; norm_num
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp h2

/-! ## 三个三分之一圈 -/

/-- 第 `j` 对的角度。 -/
def ang (v : ℝ) (j : ℕ) : ℝ := π + 2 * arctan v + j * (2 * π / 3)
/-- 第 `j` 对水平投影的第一坐标。 -/
def ax (v : ℝ) (j : ℕ) : ℝ := (-1 + √14 * cos (ang v j)) / 6
/-- 第 `j` 对水平投影的第二坐标。 -/
def ay (v : ℝ) (j : ℕ) : ℝ := √7 * sin (ang v j) / 3
/-- 第 `j` 对的高度。 -/
def ah (v : ℝ) (j : ℕ) : ℝ := √(1 - ax v j ^ 2 - ay v j ^ 2)

theorem designArc_eq (v : ℝ) : designArc v =
    ![xyz 1 0 0,
      pairPoint (ax v 0) (ay v 0), reflection mirrorNormal (pairPoint (ax v 0) (ay v 0)),
      pairPoint (ax v 1) (ay v 1), reflection mirrorNormal (pairPoint (ax v 1) (ay v 1)),
      pairPoint (ax v 2) (ay v 2), reflection mirrorNormal (pairPoint (ax v 2) (ay v 2))] := rfl

theorem sqrt3_sq : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
theorem sqrt7_sq : √7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
theorem sqrt14_sq : √14 ^ 2 = 14 := Real.sq_sqrt (by norm_num)

theorem cos_third : cos (2 * π / 3) = -1 / 2 := by
  rw [show 2 * π / 3 = π - π / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]; ring
theorem sin_third : sin (2 * π / 3) = √3 / 2 := by
  rw [show 2 * π / 3 = π - π / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]

theorem ang1 (v : ℝ) : ang v 1 = ang v 0 + 2 * π / 3 := by
  simp only [ang]; push_cast; ring
theorem ang2 (v : ℝ) : ang v 2 = ang v 0 + 2 * π / 3 + 2 * π / 3 := by
  simp only [ang]; push_cast; ring

theorem cos_rot (t : ℝ) : cos (t + 2 * π / 3) = -cos t / 2 - √3 / 2 * sin t := by
  rw [cos_add, cos_third, sin_third]; ring
theorem sin_rot (t : ℝ) : sin (t + 2 * π / 3) = -sin t / 2 + √3 / 2 * cos t := by
  rw [sin_add, cos_third, sin_third]; ring

theorem cs1 (v : ℝ) :
    cos (ang v 1) = -cos (ang v 0) / 2 - √3 / 2 * sin (ang v 0) ∧
    sin (ang v 1) = -sin (ang v 0) / 2 + √3 / 2 * cos (ang v 0) := by
  rw [ang1]; exact ⟨cos_rot _, sin_rot _⟩

theorem cs2 (v : ℝ) :
    cos (ang v 2) = -cos (ang v 0) / 2 + √3 / 2 * sin (ang v 0) ∧
    sin (ang v 2) = -sin (ang v 0) / 2 - √3 / 2 * cos (ang v 0) := by
  rw [ang2]
  simp only [cos_rot, sin_rot]
  constructor
  · linear_combination (-cos (ang v 0) / 4) * sqrt3_sq
  · linear_combination (-sin (ang v 0) / 4) * sqrt3_sq

/-! ## 投影与高度 -/

theorem proj_lt (v : ℝ) (j : ℕ) : ax v j ^ 2 + ay v j ^ 2 < 1 := by
  have hcs := sin_sq_add_cos_sq (ang v j)
  have key : ax v j ^ 2 + ay v j ^ 2 =
      (29 - 2 * √14 * cos (ang v j) - 14 * cos (ang v j) ^ 2) / 36 := by
    simp only [ax, ay]
    linear_combination (cos (ang v j) ^ 2 / 36) * sqrt14_sq +
      (sin (ang v j) ^ 2 / 9) * sqrt7_sq + (7 / 9 : ℝ) * hcs
  have sq : (√14 * cos (ang v j) + 1) ^ 2 =
      14 * cos (ang v j) ^ 2 + 2 * √14 * cos (ang v j) + 1 := by
    linear_combination (cos (ang v j) ^ 2) * sqrt14_sq
  rw [key]
  nlinarith [sq_nonneg (√14 * cos (ang v j) + 1)]

theorem height_pos (v : ℝ) (j : ℕ) : 0 < ah v j :=
  Real.sqrt_pos.mpr (by linarith [proj_lt v j])

theorem height_sq (v : ℝ) (j : ℕ) : ah v j ^ 2 = 1 - ax v j ^ 2 - ay v j ^ 2 :=
  Real.sq_sqrt (by linarith [proj_lt v j])

theorem back_eq (x y : ℝ) : reflection mirrorNormal (pairPoint x y) = pairBack x y := by
  have hi : ⟪pairPoint x y, mirrorNormal⟫ = √(1 - x ^ 2 - y ^ 2) := by
    rw [ip]; simp [pairPoint, mirrorNormal, xyz_apply0, xyz_apply1, xyz_apply2]
  rw [reflection, hi]
  apply ext3 <;> simp [pairPoint, pairBack, mirrorNormal, xyz_apply0, xyz_apply1, xyz_apply2]
  ring

/-! ## 设计弧各点的坐标 -/

theorem d0 (v : ℝ) : designArc v 0 = xyz 1 0 0 := rfl
theorem d1 (v : ℝ) : designArc v 1 = xyz (ax v 0) (ay v 0) (ah v 0) := rfl
theorem d3 (v : ℝ) : designArc v 3 = xyz (ax v 1) (ay v 1) (ah v 1) := rfl
theorem d5 (v : ℝ) : designArc v 5 = xyz (ax v 2) (ay v 2) (ah v 2) := rfl
theorem d2 (v : ℝ) : designArc v 2 = xyz (ax v 0) (ay v 0) (-ah v 0) := by
  change reflection mirrorNormal (pairPoint (ax v 0) (ay v 0)) = _
  rw [back_eq]; rfl
theorem d4 (v : ℝ) : designArc v 4 = xyz (ax v 1) (ay v 1) (-ah v 1) := by
  change reflection mirrorNormal (pairPoint (ax v 1) (ay v 1)) = _
  rw [back_eq]; rfl
theorem d6 (v : ℝ) : designArc v 6 = xyz (ax v 2) (ay v 2) (-ah v 2) := by
  change reflection mirrorNormal (pairPoint (ax v 2) (ay v 2)) = _
  rw [back_eq]; rfl

/-! ## 三对投影的和与二阶矩 -/

theorem sums (v : ℝ) :
    ax v 0 + ax v 1 + ax v 2 = -1 / 2 ∧ ay v 0 + ay v 1 + ay v 2 = 0 ∧
    ax v 0 ^ 2 + ax v 1 ^ 2 + ax v 2 ^ 2 = 2 / 3 ∧
    ay v 0 ^ 2 + ay v 1 ^ 2 + ay v 2 ^ 2 = 7 / 6 ∧
    ax v 0 * ay v 0 + ax v 1 * ay v 1 + ax v 2 * ay v 2 = 0 := by
  obtain ⟨c1, s1⟩ := cs1 v
  obtain ⟨c2, s2⟩ := cs2 v
  have hcs := sin_sq_add_cos_sq (ang v 0)
  simp only [ax, ay, c1, s1, c2, s2]
  set c := cos (ang v 0)
  set s := sin (ang v 0)
  refine ⟨by ring, by ring, ?_, ?_, ?_⟩
  · linear_combination ((c ^ 2 * 3 / 2 + √3 ^ 2 / 2 * s ^ 2) / 36) * sqrt14_sq +
      (7 / 36 * s ^ 2) * sqrt3_sq + (7 / 12 : ℝ) * hcs
  · linear_combination ((s ^ 2 * 3 / 2 + √3 ^ 2 / 2 * c ^ 2) / 9) * sqrt7_sq +
      (7 / 18 * c ^ 2) * sqrt3_sq + (7 / 6 : ℝ) * hcs
  · linear_combination (-(√7 * √14 * c * s) / 36) * sqrt3_sq

/-! ## 第二部分：设计弧是二设计 -/

theorem arc_design (v : ℝ) : IsDesign2 (designArc v) := by
  obtain ⟨sx, sy, sxx, syy, sxy⟩ := sums v
  have h0 := height_sq v 0
  have h1 := height_sq v 1
  have h2 := height_sq v 2
  refine ⟨?_, ?_⟩
  · change ∑ i, designArc v i = 0
    rw [Fin.sum_univ_seven, d0, d1, d2, d3, d4, d5, d6]
    apply ext3
    · simp only [PiLp.add_apply, xyz_apply0, PiLp.zero_apply]; linarith
    · simp only [PiLp.add_apply, xyz_apply1, PiLp.zero_apply]; linarith
    · simp only [PiLp.add_apply, xyz_apply2, PiLp.zero_apply]; ring
  · intro a b
    rw [Fin.sum_univ_seven, d0, d1, d2, d3, d4, d5, d6]
    fin_cases a <;> fin_cases b <;>
      simp only [xyz_apply0, xyz_apply1, xyz_apply2, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Fin.isValue, ite_true, Nat.cast_ofNat] <;> norm_num
    all_goals nlinarith

/-! ## 第二部分：七点两两不同 -/

theorem cos_eq_of_ax {v : ℝ} {j k : ℕ} (h : ax v j = ax v k) : cos (ang v j) = cos (ang v k) := by
  have h14 : (0 : ℝ) < √14 := Real.sqrt_pos.mpr (by norm_num)
  simp only [ax] at h
  have : √14 * cos (ang v j) = √14 * cos (ang v k) := by linarith
  exact mul_left_cancel₀ h14.ne' this

theorem sin_eq_of_ay {v : ℝ} {j k : ℕ} (h : ay v j = ay v k) : sin (ang v j) = sin (ang v k) := by
  have h7 : (0 : ℝ) < √7 := Real.sqrt_pos.mpr (by norm_num)
  simp only [ay] at h
  have : √7 * sin (ang v j) = √7 * sin (ang v k) := by linarith
  exact mul_left_cancel₀ h7.ne' this

/-- 不同的两对有不同的水平投影。 -/
theorem ne_proj (v : ℝ) (j k : ℕ) (hj : j < 3) (hk : k < 3) (hjk : j ≠ k) :
    ¬(ax v j = ax v k ∧ ay v j = ay v k) := by
  rintro ⟨hx, hy⟩
  have hc := cos_eq_of_ax hx
  have hs := sin_eq_of_ay hy
  obtain ⟨c1, s1⟩ := cs1 v
  obtain ⟨c2, s2⟩ := cs2 v
  have hcs := sin_sq_add_cos_sq (ang v 0)
  have h3 := sqrt3_sq
  interval_cases j <;> interval_cases k <;> simp only [c1, s1, c2, s2] at hc hs <;>
    first
    | exact hjk rfl
    | nlinarith [sq_nonneg (cos (ang v 0)), sq_nonneg (sin (ang v 0)),
        sq_nonneg (√3 * cos (ang v 0)), sq_nonneg (√3 * sin (ang v 0))]

theorem arc_injective (v : ℝ) : Function.Injective (designArc v) := by
  have p0 := height_pos v 0
  have p1 := height_pos v 1
  have p2 := height_pos v 2
  intro i j h
  have hz := congrArg (fun p : E => p 2) h
  have hx := congrArg (fun p : E => p 0) h
  have hy := congrArg (fun p : E => p 1) h
  simp only at hz hx hy
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, d0, d1, d2, d3, d4, d5,
      d6, xyz_apply0, xyz_apply1, xyz_apply2] at hz hx hy ⊢ <;>
    first
    | (exfalso; linarith)
    | exact absurd ⟨hx, hy⟩ (ne_proj v _ _ (by norm_num) (by norm_num) (by norm_num))

theorem arc_unit (v : ℝ) (i : Fin 7) : ‖designArc v i‖ = 1 := by
  apply unit_of_coord
  have h0 := height_sq v 0
  have h1 := height_sq v 1
  have h2 := height_sq v 2
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, d0, d1, d2, d3, d4, d5,
      d6, xyz_apply0, xyz_apply1, xyz_apply2] <;> nlinarith

theorem arc_config (v : ℝ) : Configuration (designArc v) := ⟨arc_injective v, arc_unit v⟩

/-! ## 第三部分：零端即参照构型 -/

theorem ang00 : ang 0 0 = π := by simp [ang, arctan_zero]

theorem m_eq : √(7 / 12) = √7 * √3 / 6 := by
  have h : (7 / 12 : ℝ) = (√7 * √3 / 6) ^ 2 := by
    rw [div_pow, mul_pow, sqrt7_sq, sqrt3_sq]; norm_num
  rw [h, Real.sqrt_sq (by positivity)]

/-- 交换第二、三两对的置换。 -/
def σ7 : Equiv.Perm (Fin 7) := (Equiv.swap (3 : Fin 7) 5).trans (Equiv.swap (4 : Fin 7) 6)

theorem σ7_0 : σ7 0 = 0 := by decide
theorem σ7_1 : σ7 1 = 1 := by decide
theorem σ7_2 : σ7 2 = 2 := by decide
theorem σ7_3 : σ7 3 = 5 := by decide
theorem σ7_4 : σ7 4 = 6 := by decide
theorem σ7_5 : σ7 5 = 3 := by decide
theorem σ7_6 : σ7 6 = 4 := by decide

/-- 参照构型的坐标，`a = (1+√14)/6`，`b = (2a-1)/4`，`m = √(7/12)`。 -/
theorem r0 : reference7 0 = xyz 1 0 0 := rfl
theorem r1 : reference7 1 = xyz (-((1 + √14) / 6)) 0 (√(1 - ((1 + √14) / 6) ^ 2)) := rfl
theorem r2 : reference7 2 = xyz (-((1 + √14) / 6)) 0 (-√(1 - ((1 + √14) / 6) ^ 2)) := rfl
theorem r3 : reference7 3 = xyz ((2 * ((1 + √14) / 6) - 1) / 4) (√(7 / 12))
    (√(1 - ((2 * ((1 + √14) / 6) - 1) / 4) ^ 2 - √(7 / 12) ^ 2)) := rfl
theorem r4 : reference7 4 = xyz ((2 * ((1 + √14) / 6) - 1) / 4) (√(7 / 12))
    (-√(1 - ((2 * ((1 + √14) / 6) - 1) / 4) ^ 2 - √(7 / 12) ^ 2)) := rfl
theorem r5 : reference7 5 = xyz ((2 * ((1 + √14) / 6) - 1) / 4) (-√(7 / 12))
    (√(1 - ((2 * ((1 + √14) / 6) - 1) / 4) ^ 2 - √(7 / 12) ^ 2)) := rfl
theorem r6 : reference7 6 = xyz ((2 * ((1 + √14) / 6) - 1) / 4) (-√(7 / 12))
    (-√(1 - ((2 * ((1 + √14) / 6) - 1) / 4) ^ 2 - √(7 / 12) ^ 2)) := rfl

theorem arc_zero : shape (designArc 0) = shape reference7 := by
  have hc0 : cos (ang 0 0) = -1 := by rw [ang00, Real.cos_pi]
  have hs0 : sin (ang 0 0) = 0 := by rw [ang00, Real.sin_pi]
  obtain ⟨c1, s1⟩ := cs1 0
  obtain ⟨c2, s2⟩ := cs2 0
  rw [hc0, hs0] at c1 s1 c2 s2
  have x0 : ax 0 0 = -((1 + √14) / 6) := by simp only [ax, hc0]; ring
  have y0 : ay 0 0 = 0 := by simp only [ay, hs0]; ring
  have x1 : ax 0 1 = (2 * ((1 + √14) / 6) - 1) / 4 := by simp only [ax, c1]; ring
  have x2 : ax 0 2 = (2 * ((1 + √14) / 6) - 1) / 4 := by simp only [ax, c2]; ring
  have y1 : ay 0 1 = -√(7 / 12) := by simp only [ay, s1, m_eq]; ring
  have y2 : ay 0 2 = √(7 / 12) := by simp only [ay, s2, m_eq]; ring
  have h0 : ah 0 0 = √(1 - ((1 + √14) / 6) ^ 2) := by
    simp only [ah, x0, y0]; congr 1; ring
  have h1 : ah 0 1 = √(1 - ((2 * ((1 + √14) / 6) - 1) / 4) ^ 2 - √(7 / 12) ^ 2) := by
    simp only [ah, x1, y1]; congr 1; ring
  have h2 : ah 0 2 = √(1 - ((2 * ((1 + √14) / 6) - 1) / 4) ^ 2 - √(7 / 12) ^ 2) := by
    simp only [ah, x2, y2]
  refine (shape_eq_iff _ _).mpr ⟨LinearIsometryEquiv.refl ℝ E, σ7, fun i => ?_⟩
  change designArc 0 i = reference7 (σ7 i)
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
  · rw [σ7_0, d0, r0]
  · rw [σ7_1, d1, r1, x0, y0, h0]
  · rw [σ7_2, d2, r2, x0, y0, h0]
  · rw [σ7_3, d3, r5, x1, y1, h1]
  · rw [σ7_4, d4, r6, x1, y1, h1]
  · rw [σ7_5, d5, r3, x2, y2, h2]
  · rw [σ7_6, d6, r4, x2, y2, h2]

end Sphere.Work.M815.V811
