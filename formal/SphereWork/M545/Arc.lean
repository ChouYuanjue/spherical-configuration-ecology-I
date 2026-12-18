import SphereWork.M545.Force3
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# M545：大圆弧及其内积的导数

对单位向量 `m`、`‖n‖ ≤ 1`、`⟪m, n⟫ = 0`，弧 `γ(s) = cos(sθ) m + sin(sθ) n` 满足
`γ' = θ(cos(sθ) n - sin(sθ) m)`、`γ'' = -θ²γ`，且 `‖γ‖ ≤ 1`、`‖γ'‖ ≤ |θ|`。
两条弧的内积 `T(s)` 的前三阶导数分别至多 `2θ`、`4θ²`、`8θ³`（`θ` 为两角的上界）。
由中值定理得到 `T'(1)` 与 `(T(1) - T(-1))/2` 相差至多 `8θ²`；由正弦、余弦的初等界，
`(T(1) - T(-1))/2` 与 `T'(0)` 相差至多 `2θ³`。
-/

noncomputable section
open scoped RealInnerProductSpace
open Set

namespace Sphere.Work.M545
open Sphere Sphere.Tasks

/-! ## 一维中值界 -/

theorem abs_sub_le_of_deriv {g g' : ℝ → ℝ} {a b C : ℝ} (hab : a ≤ b)
    (hd : ∀ x, HasDerivAt g (g' x) x) (hb : ∀ x ∈ Icc a b, |g' x| ≤ C) :
    |g b - g a| ≤ C * (b - a) := by
  have := norm_image_sub_le_of_norm_deriv_le_segment' (f := g) (f' := g') (C := C)
    (fun x _ => (hd x).hasDerivWithinAt) (fun x hx => by
      rw [Real.norm_eq_abs]; exact hb x (Ico_subset_Icc_self hx)) b ⟨hab, le_rfl⟩
  simpa [Real.norm_eq_abs] using this

/-! ## 单条弧 -/

def arc (m n : E) (θ s : ℝ) : E := Real.cos (s * θ) • m + Real.sin (s * θ) • n
def arc1 (m n : E) (θ s : ℝ) : E := θ • (Real.cos (s * θ) • n - Real.sin (s * θ) • m)

theorem hasDerivAt_arc (m n : E) (θ s : ℝ) :
    HasDerivAt (fun s => arc m n θ s) (arc1 m n θ s) s := by
  have h1 : HasDerivAt (fun s : ℝ => s * θ) θ s := by
    simpa using (hasDerivAt_id s).mul_const θ
  have hc : HasDerivAt (fun s => Real.cos (s * θ)) (-Real.sin (s * θ) * θ) s := h1.cos
  have hs : HasDerivAt (fun s => Real.sin (s * θ)) (Real.cos (s * θ) * θ) s := h1.sin
  have h := (hc.smul_const m).add (hs.smul_const n)
  have e : arc1 m n θ s = (-Real.sin (s * θ) * θ) • m + (Real.cos (s * θ) * θ) • n := by
    unfold arc1; module
  rw [e]; exact h

theorem hasDerivAt_arc1 (m n : E) (θ s : ℝ) :
    HasDerivAt (fun s => arc1 m n θ s) (-(θ ^ 2) • arc m n θ s) s := by
  have h1 : HasDerivAt (fun s : ℝ => s * θ) θ s := by
    simpa using (hasDerivAt_id s).mul_const θ
  have hc : HasDerivAt (fun s => Real.cos (s * θ)) (-Real.sin (s * θ) * θ) s := h1.cos
  have hs : HasDerivAt (fun s => Real.sin (s * θ)) (Real.cos (s * θ) * θ) s := h1.sin
  have h := ((hc.smul_const n).sub (hs.smul_const m)).const_smul θ
  have e : -(θ ^ 2) • arc m n θ s =
      θ • ((-Real.sin (s * θ) * θ) • n - (Real.cos (s * θ) * θ) • m) := by
    unfold arc; module
  rw [e]; exact h

section unit
variable {m n : E} (hm : ‖m‖ = 1) (hn : ‖n‖ ≤ 1) (hmn : ⟪m, n⟫ = 0)
include hm hn hmn

omit hn in
theorem arc_norm_sq (θ s : ℝ) :
    ‖arc m n θ s‖ ^ 2 = Real.cos (s * θ) ^ 2 + Real.sin (s * θ) ^ 2 * ‖n‖ ^ 2 := by
  unfold arc
  rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right, hmn,
    hm, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs]
  ring

theorem arc_norm_le (θ s : ℝ) : ‖arc m n θ s‖ ≤ 1 := by
  have h := arc_norm_sq hm hmn θ s
  have h2 : ‖n‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg n]
  have h3 : ‖arc m n θ s‖ ^ 2 ≤ 1 := by
    rw [h]; nlinarith [Real.sin_sq_add_cos_sq (s * θ), sq_nonneg (Real.sin (s * θ))]
  nlinarith [norm_nonneg (arc m n θ s)]

theorem arc1_norm_le (θ s : ℝ) : ‖arc1 m n θ s‖ ≤ |θ| := by
  have h : ‖Real.cos (s * θ) • n - Real.sin (s * θ) • m‖ ^ 2 =
      Real.cos (s * θ) ^ 2 * ‖n‖ ^ 2 + Real.sin (s * θ) ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm, hmn, hm, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs,
      sq_abs]
    ring
  have h2 : ‖n‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg n]
  have h3 : ‖Real.cos (s * θ) • n - Real.sin (s * θ) • m‖ ≤ 1 := by
    have : ‖Real.cos (s * θ) • n - Real.sin (s * θ) • m‖ ^ 2 ≤ 1 := by
      rw [h]; nlinarith [Real.sin_sq_add_cos_sq (s * θ), sq_nonneg (Real.cos (s * θ))]
    nlinarith [norm_nonneg (Real.cos (s * θ) • n - Real.sin (s * θ) • m)]
  unfold arc1
  rw [norm_smul, Real.norm_eq_abs]
  calc |θ| * ‖Real.cos (s * θ) • n - Real.sin (s * θ) • m‖ ≤ |θ| * 1 :=
        mul_le_mul_of_nonneg_left h3 (abs_nonneg θ)
    _ = |θ| := mul_one _

end unit

/-! ## 两条弧的内积 -/

section pair
variable (mi ni mj nj : E) (ti tj : ℝ)

def PT (s : ℝ) : ℝ := ⟪arc mi ni ti s, arc mj nj tj s⟫
def PT1 (s : ℝ) : ℝ := ⟪arc1 mi ni ti s, arc mj nj tj s⟫ + ⟪arc mi ni ti s, arc1 mj nj tj s⟫
def PT2 (s : ℝ) : ℝ :=
  -(ti ^ 2 + tj ^ 2) * PT mi ni mj nj ti tj s + 2 * ⟪arc1 mi ni ti s, arc1 mj nj tj s⟫
def PT3 (s : ℝ) : ℝ :=
  -(ti ^ 2 + tj ^ 2) * PT1 mi ni mj nj ti tj s -
    2 * (ti ^ 2 * ⟪arc mi ni ti s, arc1 mj nj tj s⟫ + tj ^ 2 * ⟪arc1 mi ni ti s, arc mj nj tj s⟫)

theorem hasDerivAt_PT (s : ℝ) :
    HasDerivAt (PT mi ni mj nj ti tj) (PT1 mi ni mj nj ti tj s) s := by
  have h := (hasDerivAt_arc mi ni ti s).inner ℝ (hasDerivAt_arc mj nj tj s)
  have e : PT1 mi ni mj nj ti tj s =
      ⟪arc mi ni ti s, arc1 mj nj tj s⟫ + ⟪arc1 mi ni ti s, arc mj nj tj s⟫ := by
    unfold PT1; ring
  rw [e]; exact h

theorem hasDerivAt_PT1 (s : ℝ) :
    HasDerivAt (PT1 mi ni mj nj ti tj) (PT2 mi ni mj nj ti tj s) s := by
  have h1 := (hasDerivAt_arc1 mi ni ti s).inner ℝ (hasDerivAt_arc mj nj tj s)
  have h2 := (hasDerivAt_arc mi ni ti s).inner ℝ (hasDerivAt_arc1 mj nj tj s)
  have h := h1.add h2
  unfold PT1 PT2 PT
  convert h using 1
  simp only [real_inner_smul_left, real_inner_smul_right]
  ring

theorem hasDerivAt_PT2 (s : ℝ) :
    HasDerivAt (PT2 mi ni mj nj ti tj) (PT3 mi ni mj nj ti tj s) s := by
  have h0 := (hasDerivAt_PT mi ni mj nj ti tj s).const_mul (-(ti ^ 2 + tj ^ 2))
  have h1 := ((hasDerivAt_arc1 mi ni ti s).inner ℝ (hasDerivAt_arc1 mj nj tj s)).const_mul 2
  have h := h0.add h1
  unfold PT2 PT3
  convert h using 1
  simp only [real_inner_smul_left, real_inner_smul_right]
  ring

end pair

theorem inner_le_mul {x y : E} {a b : ℝ} (hx : ‖x‖ ≤ a) (hy : ‖y‖ ≤ b) : |⟪x, y⟫| ≤ a * b :=
  (abs_real_inner_le_norm x y).trans (mul_le_mul hx hy (norm_nonneg _)
    ((norm_nonneg _).trans hx))

section pairb
variable {mi ni mj nj : E} {ti tj θ : ℝ}
  (hmi : ‖mi‖ = 1) (hni : ‖ni‖ ≤ 1) (hoi : ⟪mi, ni⟫ = 0)
  (hmj : ‖mj‖ = 1) (hnj : ‖nj‖ ≤ 1) (hoj : ⟪mj, nj⟫ = 0)
  (hti : |ti| ≤ θ) (htj : |tj| ≤ θ)
include hmi hni hoi hmj hnj hoj hti htj

omit hti htj in
theorem PT_bound (s : ℝ) : |PT mi ni mj nj ti tj s| ≤ 1 := by
  have := inner_le_mul (arc_norm_le hmi hni hoi ti s) (arc_norm_le hmj hnj hoj tj s)
  unfold PT; linarith

theorem PT1_bound (s : ℝ) : |PT1 mi ni mj nj ti tj s| ≤ 2 * θ := by
  have h1 := inner_le_mul ((arc1_norm_le hmi hni hoi ti s).trans hti)
    (arc_norm_le hmj hnj hoj tj s)
  have h2 := inner_le_mul (arc_norm_le hmi hni hoi ti s)
    ((arc1_norm_le hmj hnj hoj tj s).trans htj)
  unfold PT1
  calc _ ≤ |⟪arc1 mi ni ti s, arc mj nj tj s⟫| + |⟪arc mi ni ti s, arc1 mj nj tj s⟫| :=
        abs_add_le _ _
    _ ≤ θ * 1 + 1 * θ := add_le_add h1 h2
    _ = 2 * θ := by ring

theorem PT2_bound (s : ℝ) : |PT2 mi ni mj nj ti tj s| ≤ 4 * θ ^ 2 := by
  have h0 := PT_bound hmi hni hoi hmj hnj hoj (ti := ti) (tj := tj) s
  have h1 := inner_le_mul ((arc1_norm_le hmi hni hoi ti s).trans hti)
    ((arc1_norm_le hmj hnj hoj tj s).trans htj)
  have hti2 : ti ^ 2 ≤ θ ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hti 2
  have htj2 : tj ^ 2 ≤ θ ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) htj 2
  unfold PT2
  have e1 : |-(ti ^ 2 + tj ^ 2) * PT mi ni mj nj ti tj s| ≤ 2 * θ ^ 2 := by
    rw [abs_mul, abs_neg, abs_of_nonneg (by positivity)]
    nlinarith [abs_nonneg (PT mi ni mj nj ti tj s), sq_nonneg ti, sq_nonneg tj]
  calc _ ≤ |-(ti ^ 2 + tj ^ 2) * PT mi ni mj nj ti tj s| +
        |2 * ⟪arc1 mi ni ti s, arc1 mj nj tj s⟫| := abs_add_le _ _
    _ ≤ 2 * θ ^ 2 + 2 * (θ * θ) := add_le_add e1 (by rw [abs_mul, abs_two]; linarith)
    _ = 4 * θ ^ 2 := by ring

theorem PT3_bound (s : ℝ) : |PT3 mi ni mj nj ti tj s| ≤ 8 * θ ^ 3 := by
  have h0 := PT1_bound hmi hni hoi hmj hnj hoj hti htj s
  have hθ : 0 ≤ θ := (abs_nonneg _).trans hti
  have h1 := inner_le_mul (arc_norm_le hmi hni hoi ti s)
    ((arc1_norm_le hmj hnj hoj tj s).trans htj)
  have h2 := inner_le_mul ((arc1_norm_le hmi hni hoi ti s).trans hti)
    (arc_norm_le hmj hnj hoj tj s)
  have hti2 : ti ^ 2 ≤ θ ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hti 2
  have htj2 : tj ^ 2 ≤ θ ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) htj 2
  unfold PT3
  have e1 : |-(ti ^ 2 + tj ^ 2) * PT1 mi ni mj nj ti tj s| ≤ 2 * θ ^ 2 * (2 * θ) := by
    rw [abs_mul, abs_neg, abs_of_nonneg (by positivity)]
    exact mul_le_mul (by linarith) h0 (abs_nonneg _) (by positivity)
  have e2 : |2 * (ti ^ 2 * ⟪arc mi ni ti s, arc1 mj nj tj s⟫ +
      tj ^ 2 * ⟪arc1 mi ni ti s, arc mj nj tj s⟫)| ≤ 2 * (θ ^ 2 * θ + θ ^ 2 * θ) := by
    rw [abs_mul, abs_two]
    refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add ?_ ?_)) (by norm_num)
    · rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
      exact mul_le_mul hti2 (by linarith) (abs_nonneg _) (by positivity)
    · rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
      exact mul_le_mul htj2 (by linarith) (abs_nonneg _) (by positivity)
  calc _ ≤ |-(ti ^ 2 + tj ^ 2) * PT1 mi ni mj nj ti tj s| +
        |2 * (ti ^ 2 * ⟪arc mi ni ti s, arc1 mj nj tj s⟫ +
          tj ^ 2 * ⟪arc1 mi ni ti s, arc mj nj tj s⟫)| := abs_sub _ _
    _ ≤ 2 * θ ^ 2 * (2 * θ) + 2 * (θ ^ 2 * θ + θ ^ 2 * θ) := add_le_add e1 e2
    _ = 8 * θ ^ 3 := by ring

/-- `T'(1)` 与对称差商。 -/
theorem PT1_one_sub :
    |PT1 mi ni mj nj ti tj 1 -
      (PT mi ni mj nj ti tj 1 - PT mi ni mj nj ti tj (-1)) / 2| ≤ 8 * θ ^ 2 := by
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (PT mi ni mj nj ti tj)
    (PT1 mi ni mj nj ti tj) (show (-1 : ℝ) < 1 by norm_num)
    (fun x _ => (hasDerivAt_PT mi ni mj nj ti tj x).continuousAt.continuousWithinAt)
    (fun x _ => hasDerivAt_PT mi ni mj nj ti tj x)
  have hb := abs_sub_le_of_deriv (g := PT1 mi ni mj nj ti tj) (g' := PT2 mi ni mj nj ti tj)
    (C := 4 * θ ^ 2) hξ.2.le (fun x => hasDerivAt_PT1 mi ni mj nj ti tj x)
    (fun x _ => PT2_bound hmi hni hoi hmj hnj hoj hti htj x)
  rw [show (1 : ℝ) - -1 = 2 by norm_num] at hslope
  rw [← hslope]
  have hθ : 0 ≤ θ := (abs_nonneg _).trans hti
  have h2 : 4 * θ ^ 2 * (1 - ξ) ≤ 8 * θ ^ 2 := by nlinarith [hξ.1, sq_nonneg θ]
  linarith [hb]

end pairb

/-! ## 奇部分的三阶界 -/

theorem cos_sin_sub (a : ℝ) {b : ℝ} (hb : 0 ≤ b) (hb1 : b ≤ 1) :
    |Real.cos a * Real.sin b - b| ≤ a ^ 2 * b / 2 + b ^ 3 / 6 := by
  have h1 : Real.sin b ≤ b := Real.sin_le hb
  have h2 : b - b ^ 3 / 6 ≤ Real.sin b := by
    rcases hb.lt_or_eq with h | h
    · exact (Real.sin_gt_sub_cube h).le
    · rw [← h]; simp
  have h3 : 0 ≤ Real.sin b :=
    Real.sin_nonneg_of_nonneg_of_le_pi hb (hb1.trans (by linarith [Real.two_le_pi]))
  have h4 := Real.one_sub_sq_div_two_le_cos (x := a)
  have h5 := Real.cos_le_one a
  rw [abs_le]
  have h6 := mul_le_mul_of_nonneg_right (show 1 - Real.cos a ≤ a ^ 2 / 2 by linarith) h3
  constructor <;> nlinarith [h6]

theorem PT_odd {mi ni mj nj : E} {ti tj θ : ℝ} (hti : 0 ≤ ti) (htj : 0 ≤ tj) (hθi : ti ≤ θ)
    (hθj : tj ≤ θ) (hθ1 : θ ≤ 1) (hB : |⟪mi, nj⟫| ≤ 1) (hC : |⟪ni, mj⟫| ≤ 1) :
    |(PT mi ni mj nj ti tj 1 - PT mi ni mj nj ti tj (-1)) / 2 - PT1 mi ni mj nj ti tj 0| ≤
      2 * θ ^ 3 := by
  have e : (PT mi ni mj nj ti tj 1 - PT mi ni mj nj ti tj (-1)) / 2 - PT1 mi ni mj nj ti tj 0 =
      (Real.cos ti * Real.sin tj - tj) * ⟪mi, nj⟫ +
        (Real.cos tj * Real.sin ti - ti) * ⟪ni, mj⟫ := by
    unfold PT PT1 arc arc1
    simp only [one_mul, neg_mul, zero_mul, Real.cos_neg, Real.sin_neg, Real.cos_zero,
      Real.sin_zero, one_smul, zero_smul, add_zero, sub_zero, neg_smul, inner_add_left,
      inner_add_right, inner_neg_left, inner_neg_right, real_inner_smul_left,
      real_inner_smul_right]
    ring
  rw [e]
  have b1 := cos_sin_sub ti htj (hθj.trans hθ1)
  have b2 := cos_sin_sub tj hti (hθi.trans hθ1)
  have c1 : ti ^ 2 * tj / 2 + tj ^ 3 / 6 ≤ θ ^ 3 := by
    have := mul_le_mul (pow_le_pow_left₀ hti hθi 2) hθj htj (sq_nonneg _)
    have := pow_le_pow_left₀ htj hθj 3
    nlinarith
  have c2 : tj ^ 2 * ti / 2 + ti ^ 3 / 6 ≤ θ ^ 3 := by
    have := mul_le_mul (pow_le_pow_left₀ htj hθj 2) hθi hti (sq_nonneg _)
    have := pow_le_pow_left₀ hti hθi 3
    nlinarith
  calc _ ≤ |(Real.cos ti * Real.sin tj - tj) * ⟪mi, nj⟫| +
        |(Real.cos tj * Real.sin ti - ti) * ⟪ni, mj⟫| := abs_add_le _ _
    _ ≤ θ ^ 3 * 1 + θ ^ 3 * 1 := by
        rw [abs_mul, abs_mul]
        have hθ3 : 0 ≤ θ ^ 3 := pow_nonneg (hti.trans hθi) 3
        exact add_le_add (mul_le_mul (b1.trans c1) hB (abs_nonneg _) hθ3)
          (mul_le_mul (b2.trans c2) hC (abs_nonneg _) hθ3)
    _ = 2 * θ ^ 3 := by ring

end Sphere.Work.M545
