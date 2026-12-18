import SphereWork.M522.Equal

/-!
# M522：九条等式下的坐标

以北极 `X₀` 为竖轴、`X₁` 的水平分量为第一轴取正交标架。北极边取等使上环三点高度为 `M`；
上环第二、三点与第一点的水平夹角由 `arccos` 读出，方向由两个定向条件确定。
下环一点与相邻两上环点内积相等，故水平分量落在两上环点方位的角平分线上；再由内积等于 `M`
解出深度 `gapDepth`（`L = X₀` 的增根由互异排除）。于是点组全等于 `gapPoints M z`，
`z` 由 `⟪X₁,X₃⟫`、`⟪X₃,X₅⟫` 与 `M` 给出。
叉积、标架与 Parseval 等式取自本人在 PR #826（M537）中的 `Frame.lean`。
-/

noncomputable section
open scoped RealInnerProductSpace
open Filter Topology

namespace Sphere.Work.M522
open Sphere Sphere.Tasks

/-! ## 叉积与标架 -/

theorem ip_self (x : E) : ⟪x, x⟫ = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by rw [ip]; ring

def cross (u w : E) : E :=
  xyz (u 1 * w 2 - u 2 * w 1) (u 2 * w 0 - u 0 * w 2) (u 0 * w 1 - u 1 * w 0)

theorem inner_cross_self_left (u w : E) : ⟪u, cross u w⟫ = 0 := by
  rw [ip]; simp only [cross, xyz_apply0, xyz_apply1, xyz_apply2]; ring

def fmap (f1 f2 f3 : E) (x : E) : E := xyz ⟪x, f1⟫ ⟪x, f2⟫ ⟪x, f3⟫

def fmapLM (f1 f2 f3 : E) : E →ₗ[ℝ] E where
  toFun := fmap f1 f2 f3
  map_add' x y := by
    ext k; fin_cases k <;> simp [fmap, xyz, inner_add_left]
  map_smul' r x := by
    ext k; fin_cases k <;> simp [fmap, xyz, real_inner_smul_left]

/-- 单位正交向量 `a, c` 与 `c × a` 的 Parseval 等式。 -/
theorem parseval {a c : E} (ha : ‖a‖ = 1) (hc : ‖c‖ = 1) (hac : ⟪a, c⟫ = 0) (x : E) :
    ⟪x, a⟫ ^ 2 + ⟪x, cross c a⟫ ^ 2 + ⟪x, c⟫ ^ 2 = ⟪x, x⟫ := by
  have ha2 := ip_self a
  rw [real_inner_self_eq_norm_sq, ha] at ha2
  have hc2 := ip_self c
  rw [real_inner_self_eq_norm_sq, hc] at hc2
  rw [ip] at hac
  simp only [ip, cross, xyz_apply0, xyz_apply1, xyz_apply2]
  linear_combination
    (-((x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) * (c 0 ^ 2 + c 1 ^ 2 + c 2 ^ 2) -
      (x 0 * c 0 + x 1 * c 1 + x 2 * c 2) ^ 2)) * ha2 +
    (-((x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) - (x 0 * a 0 + x 1 * a 1 + x 2 * a 2) ^ 2)) * hc2 +
    (2 * (x 0 * c 0 + x 1 * c 1 + x 2 * c 2) * (x 0 * a 0 + x 1 * a 1 + x 2 * a 2) -
      (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) * (a 0 * c 0 + a 1 * c 1 + a 2 * c 2)) * hac

theorem norm_of_sq {p q : E} (h : ⟪p, p⟫ = ⟪q, q⟫) : ‖p‖ = ‖q‖ := by
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h

theorem fmap_norm {a c : E} (ha : ‖a‖ = 1) (hc : ‖c‖ = 1) (hac : ⟪a, c⟫ = 0) (x : E) :
    ‖fmap a (cross c a) c x‖ = ‖x‖ := by
  apply norm_of_sq
  rw [fmap, inner_xyz, ← parseval ha hc hac x]
  ring

/-- 标架给出的线性等距。 -/
def frameO {a c : E} (ha : ‖a‖ = 1) (hc : ‖c‖ = 1) (hac : ⟪a, c⟫ = 0) : O :=
  (LinearIsometry.mk (fmapLM a (cross c a) c) (fmap_norm ha hc hac)).toLinearIsometryEquiv rfl

theorem frameO_apply {a c : E} (ha : ‖a‖ = 1) (hc : ‖c‖ = 1) (hac : ⟪a, c⟫ = 0) (x : E) :
    frameO ha hc hac x = xyz ⟪x, a⟫ ⟪x, cross c a⟫ ⟪x, c⟫ := rfl

/-! ## 下环点 -/

theorem polar_eq (z a : ℝ) :
    polar z a = xyz (Real.sqrt (1 - z ^ 2) * Real.cos a) (Real.sqrt (1 - z ^ 2) * Real.sin a) z :=
  rfl

theorem le_one_of_sq {w : ℝ} (h : w ^ 2 ≤ 1) : w ≤ 1 := by nlinarith

/-- 与两上环点内积都为 `M` 的单位向量在角平分线上，深度为 `gapDepth`。 -/
theorem lower_pt {M α ω : ℝ} (hM0 : 0 < M) (hM1 : M < 1) (hω0 : 0 < ω) (hω1 : ω < Real.pi)
    {L : E} (hL : ‖L‖ = 1) (hne : L ≠ xyz 0 0 1) (h1 : ⟪L, polar M α⟫ = M)
    (h2 : ⟪L, polar M (α + ω)⟫ = M) : L = polar (-(gapDepth M ω)) (α + ω / 2) := by
  obtain ⟨r, hr⟩ : ∃ r, r = Real.sqrt (1 - M ^ 2) := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hr]; exact Real.sqrt_pos.mpr (by nlinarith)
  have hr2 : r ^ 2 = 1 - M ^ 2 := by rw [hr]; exact Real.sq_sqrt (by nlinarith)
  obtain ⟨φ, hφ⟩ : ∃ φ, φ = α + ω / 2 := ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = ω / 2 := ⟨_, rfl⟩
  have ea : α = φ - δ := by rw [hφ, hδ]; ring
  have eb : α + ω = φ + δ := by rw [hφ, hδ]; ring
  have hsd : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hcd : 0 < Real.cos δ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith [Real.pi_pos]⟩
  have hcs := Real.cos_sq_add_sin_sq φ
  obtain ⟨x, y, w, rfl⟩ : ∃ x y w, L = xyz x y w := ⟨L 0, L 1, L 2, xyz_eta L⟩
  rw [polar_eq, inner_xyz, ← hr, eb, Real.cos_add, Real.sin_add] at h2
  rw [polar_eq, inner_xyz, ← hr, ea, Real.cos_sub, Real.sin_sub] at h1
  have hy0 : -(x * Real.sin φ) + y * Real.cos φ = 0 := by
    have h3 : 2 * r * Real.sin δ * (-(x * Real.sin φ) + y * Real.cos φ) = 0 := by
      linear_combination h2 - h1
    rcases mul_eq_zero.mp h3 with h | h
    · exfalso; have := mul_pos (mul_pos two_pos hr0) hsd; linarith
    · exact h
  obtain ⟨x', hx'⟩ : ∃ x', x' = x * Real.cos φ + y * Real.sin φ := ⟨_, rfl⟩
  have hxe : x = x' * Real.cos φ := by
    rw [hx']; linear_combination (-(Real.sin φ)) * hy0 - x * hcs
  have hye : y = x' * Real.sin φ := by
    rw [hx']; linear_combination Real.cos φ * hy0 - y * hcs
  have hunit : x' ^ 2 + w ^ 2 = 1 := by
    have h := ip_self (xyz x y w)
    rw [real_inner_self_eq_norm_sq, hL] at h
    simp only [xyz_apply0, xyz_apply1, xyz_apply2] at h
    rw [hxe, hye] at h
    linear_combination -h - x' ^ 2 * hcs
  have hcon : r * Real.cos δ * x' = M * (1 - w) := by
    rw [hx']; linear_combination h1 + (r * Real.sin δ) * hy0
  have hw1 : w < 1 := by
    rcases lt_or_eq_of_le (le_one_of_sq (show w ^ 2 ≤ 1 by linarith [sq_nonneg x'])) with h | h
    · exact h
    · exfalso
      have hx0 : x' = 0 := by
        have : x' ^ 2 = 0 := by rw [h] at hunit; linarith
        exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
      apply hne
      rw [hxe, hye, hx0, h]
      simp
  have hx'0 : 0 < x' := by
    have : 0 < r * Real.cos δ * x' := by rw [hcon]; exact mul_pos hM0 (by linarith)
    exact pos_of_mul_pos_right this (mul_pos hr0 hcd).le
  -- 深度
  have ht' : (1 - M ^ 2) * Real.cos (ω / 2) ^ 2 = r ^ 2 * Real.cos δ ^ 2 := by rw [hr2, hδ]
  have htp : 0 < r ^ 2 * Real.cos δ ^ 2 := by positivity
  have hwd : w = -gapDepth M ω := by
    unfold gapDepth
    simp only
    rw [ht']
    have hden : 0 < r ^ 2 * Real.cos δ ^ 2 + M ^ 2 := by positivity
    have hx2 : x' ^ 2 = (1 - w) * (1 + w) := by linear_combination hunit
    have hsq : (r * Real.cos δ * x') ^ 2 = (M * (1 - w)) ^ 2 := by rw [hcon]
    have hk : r ^ 2 * Real.cos δ ^ 2 * ((1 - w) * (1 + w)) = M ^ 2 * (1 - w) ^ 2 := by
      linear_combination hsq - (r ^ 2 * Real.cos δ ^ 2) * hx2
    have h1w : 0 < 1 - w := by linarith
    have hk2 : r ^ 2 * Real.cos δ ^ 2 * (1 + w) = M ^ 2 * (1 - w) := by
      apply mul_left_cancel₀ h1w.ne'
      linear_combination hk
    rw [eq_neg_iff_add_eq_zero, add_div' _ _ _ hden.ne', div_eq_zero_iff]
    left
    linear_combination hk2
  have hsqrt : Real.sqrt (1 - (-gapDepth M ω) ^ 2) = x' := by
    rw [← hwd, show 1 - w ^ 2 = x' ^ 2 by linarith, Real.sqrt_sq hx'0.le]
  rw [polar_eq, hsqrt, ← hwd, ← hφ, hxe, hye]

/-! ## 北极标架 -/

/-- 第一上环点的水平方向。 -/
def E1 (X : Points 7) : E := ‖X 1 - ⟪X 0, X 1⟫ • X 0‖⁻¹ • (X 1 - ⟪X 0, X 1⟫ • X 0)

/-- 第二水平方向。 -/
def E2 (X : Points 7) : E := cross (X 0) (E1 X)

/-- 上环两点的水平夹角余弦。 -/
def cosU (M t : ℝ) : ℝ := (t - M ^ 2) / (1 - M ^ 2)

/-- 三个间隙参数。 -/
def gapZ (M : ℝ) (X : Points 7) : Vec 3 :=
  ![Real.arccos (cosU M ⟪X 1, X 3⟫) - 2 * Real.pi / 3,
    Real.arccos (cosU M ⟪X 3, X 5⟫) - 2 * Real.pi / 3,
    2 * Real.pi - Real.arccos (cosU M ⟪X 1, X 3⟫) - Real.arccos (cosU M ⟪X 3, X 5⟫) -
      2 * Real.pi / 3]

theorem gapZ_sum (M : ℝ) (X : Points 7) : ∑ i, gapZ M X i = 0 := by
  simp only [gapZ, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

section frame
variable {M : ℝ} {X : Points 7} (hX : ∀ i, ‖X i‖ = 1) (hM0 : 0 < M) (hM1 : M < 1)
  (e01 : ⟪X 0, X 1⟫ = M)
include hX hM0 hM1 e01

omit hM0 hM1 in
theorem E1_eq : E1 X = (Real.sqrt (1 - M ^ 2))⁻¹ • (X 1 - M • X 0) := by
  have hn : ‖X 1 - M • X 0‖ = Real.sqrt (1 - M ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq]
    congr 1
    rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hX 0, hX 1, real_inner_comm,
      e01]
    ring
  unfold E1
  rw [e01, hn]

theorem E1_norm : ‖E1 X‖ = 1 := by
  rw [E1_eq hX e01]
  have hr : 0 < Real.sqrt (1 - M ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
  have hn : ‖X 1 - M • X 0‖ = Real.sqrt (1 - M ^ 2) := by
    have := congrArg norm (E1_eq hX e01)
    unfold E1 at this
    rw [e01] at this
    rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq]
    congr 1
    rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hX 0, hX 1, real_inner_comm,
      e01]
    ring
  rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hr, hn, inv_mul_cancel₀ hr.ne']

omit hM0 hM1 in
theorem E1_perp : ⟪E1 X, X 0⟫ = 0 := by
  rw [E1_eq hX e01, real_inner_smul_left, inner_sub_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, hX 0, real_inner_comm, e01]
  ring

theorem E1_inner (k : Fin 7) (hk : ⟪X 0, X k⟫ = M) :
    ⟪X k, E1 X⟫ = Real.sqrt (1 - M ^ 2) * cosU M ⟪X 1, X k⟫ := by
  have hr : 0 < Real.sqrt (1 - M ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
  have hr2 : Real.sqrt (1 - M ^ 2) ^ 2 = 1 - M ^ 2 := Real.sq_sqrt (by nlinarith)
  rw [E1_eq hX e01, real_inner_smul_right, inner_sub_right, real_inner_smul_right,
    real_inner_comm (X 1), real_inner_comm (X 0), hk]
  unfold cosU
  obtain ⟨r, hr'⟩ : ∃ r, r = Real.sqrt (1 - M ^ 2) := ⟨_, rfl⟩
  rw [← hr'] at hr hr2 ⊢
  rw [← hr2]
  field_simp

end frame

/-! ## 平面角 -/

theorem angle_one {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1) (hs : 0 < s) :
    Real.cos (Real.arccos c) = c ∧ Real.sin (Real.arccos c) = s := by
  have hc1 : -1 ≤ c := by nlinarith
  have hc2 : c ≤ 1 := by nlinarith
  refine ⟨Real.cos_arccos hc1 hc2, ?_⟩
  rw [Real.sin_arccos, show 1 - c ^ 2 = s ^ 2 by linarith, Real.sqrt_sq hs.le]

theorem angle_add {c3 s3 c5 s5 : ℝ} (h3 : c3 ^ 2 + s3 ^ 2 = 1) (h5 : c5 ^ 2 + s5 ^ 2 = 1)
    (hs3 : 0 < s3) (hdet : 0 < c3 * s5 - s3 * c5) :
    Real.cos (Real.arccos c3 + Real.arccos (c3 * c5 + s3 * s5)) = c5 ∧
      Real.sin (Real.arccos c3 + Real.arccos (c3 * c5 + s3 * s5)) = s5 := by
  obtain ⟨a1, a2⟩ := angle_one h3 hs3
  have hk : (c3 * c5 + s3 * s5) ^ 2 + (c3 * s5 - s3 * c5) ^ 2 = 1 := by
    nlinarith [h3, h5]
  obtain ⟨b1, b2⟩ := angle_one hk hdet
  rw [Real.cos_add, Real.sin_add, a1, a2, b1, b2]
  constructor
  · linear_combination c5 * h3
  · linear_combination s5 * h3

theorem arccos_mem {c : ℝ} (h : |c| < 1) : 0 < Real.arccos c ∧ Real.arccos c < Real.pi := by
  obtain ⟨h1, h2⟩ := abs_lt.mp h
  exact ⟨Real.arccos_pos.mpr h2, Real.arccos_lt_pi.mpr h1⟩

/-! ## 坐标表示 -/

/-- 北极标架下的坐标。 -/
def cooQ (X : Points 7) (x : E) : E := xyz ⟪x, E1 X⟫ ⟪x, E2 X⟫ ⟪x, X 0⟫

theorem one_sub_sq_pos {M : ℝ} (hM0 : 0 < M) (hM1 : M < 1) : 0 < 1 - M ^ 2 := by nlinarith

theorem circ_div {r a b M : ℝ} (hr0 : 0 < r) (hr2 : r ^ 2 = 1 - M ^ 2)
    (h : (r * a) ^ 2 + b ^ 2 + M ^ 2 = 1) : a ^ 2 + (b / r) ^ 2 = 1 := by
  have hb : b = r * (b / r) := by field_simp
  rw [hb] at h
  have : r ^ 2 * (a ^ 2 + (b / r) ^ 2) = r ^ 2 * 1 := by linear_combination h - hr2
  exact mul_left_cancel₀ (by positivity) this

section upper
variable {M : ℝ} {X : Points 7} (hX : ∀ i, ‖X i‖ = 1) (hM0 : 0 < M) (hM1 : M < 1)
  (e01 : ⟪X 0, X 1⟫ = M) (e03 : ⟪X 0, X 3⟫ = M) (e05 : ⟪X 0, X 5⟫ = M)
  (ho3 : 0 < ⟪X 3, E2 X⟫) (ho5 : 0 < ⟪X 3, E1 X⟫ * ⟪X 5, E2 X⟫ - ⟪X 3, E2 X⟫ * ⟪X 5, E1 X⟫)
include hX hM0 hM1 e01 e03 e05 ho3 ho5

/-- 上环三点与北极的坐标。 -/
theorem upper_rep :
    cooQ X (X 0) = xyz 0 0 1 ∧ cooQ X (X 1) = polar M 0 ∧
    cooQ X (X 3) = polar M (Real.arccos (cosU M ⟪X 1, X 3⟫)) ∧
    cooQ X (X 5) = polar M (Real.arccos (cosU M ⟪X 1, X 3⟫) +
      Real.arccos (cosU M ⟪X 3, X 5⟫)) ∧
    (0 < ⟪X 3, E2 X⟫ / Real.sqrt (1 - M ^ 2)) ∧
    cosU M ⟪X 3, X 5⟫ = cosU M ⟪X 1, X 3⟫ * cosU M ⟪X 1, X 5⟫ +
      ⟪X 3, E2 X⟫ / Real.sqrt (1 - M ^ 2) * (⟪X 5, E2 X⟫ / Real.sqrt (1 - M ^ 2)) ∧
    (cosU M ⟪X 1, X 3⟫ ^ 2 + (⟪X 3, E2 X⟫ / Real.sqrt (1 - M ^ 2)) ^ 2 = 1) ∧
    0 < cosU M ⟪X 1, X 3⟫ * (⟪X 5, E2 X⟫ / Real.sqrt (1 - M ^ 2)) -
      ⟪X 3, E2 X⟫ / Real.sqrt (1 - M ^ 2) * cosU M ⟪X 1, X 5⟫ := by
  have he1 := E1_norm hX hM0 hM1 e01
  have he13 := E1_perp hX e01
  have hpar : ∀ x, ⟪x, E1 X⟫ ^ 2 + ⟪x, E2 X⟫ ^ 2 + ⟪x, X 0⟫ ^ 2 = ⟪x, x⟫ :=
    parseval he1 (hX 0) he13
  have hM2 := one_sub_sq_pos hM0 hM1
  obtain ⟨r, hr⟩ : ∃ r, r = Real.sqrt (1 - M ^ 2) := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hr]; exact Real.sqrt_pos.mpr hM2
  have hr2 : r ^ 2 = 1 - M ^ 2 := by rw [hr]; exact Real.sq_sqrt hM2.le
  rw [← hr]
  have hunit : ∀ i, ⟪X i, X i⟫ = 1 := fun i => by
    rw [real_inner_self_eq_norm_sq, hX i]; norm_num
  have a1 := E1_inner hX hM0 hM1 e01 1 e01
  have a3 := E1_inner hX hM0 hM1 e01 3 e03
  have a5 := E1_inner hX hM0 hM1 e01 5 e05
  rw [← hr] at a1 a3 a5
  have hc1 : cosU M ⟪X 1, X 1⟫ = 1 := by
    unfold cosU; rw [hunit 1, div_self hM2.ne']
  rw [hc1, mul_one] at a1
  have p1 := hpar (X 1)
  have p3 := hpar (X 3)
  have p5 := hpar (X 5)
  rw [hunit, a1, real_inner_comm (X 0) (X 1), e01] at p1
  rw [hunit, a3, real_inner_comm (X 0) (X 3), e03] at p3
  rw [hunit, a5, real_inner_comm (X 0) (X 5), e05] at p5
  have b1 : ⟪X 1, E2 X⟫ = 0 := by
    have : ⟪X 1, E2 X⟫ ^ 2 = 0 := by linarith
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
  have h33 := circ_div hr0 hr2 p3
  have h55 := circ_div hr0 hr2 p5
  have hs3 : 0 < ⟪X 3, E2 X⟫ / r := div_pos ho3 hr0
  have hb3 : ⟪X 3, E2 X⟫ = r * (⟪X 3, E2 X⟫ / r) := by field_simp
  have hb5 : ⟪X 5, E2 X⟫ = r * (⟪X 5, E2 X⟫ / r) := by field_simp
  have hdet : 0 < cosU M ⟪X 1, X 3⟫ * (⟪X 5, E2 X⟫ / r) -
      ⟪X 3, E2 X⟫ / r * cosU M ⟪X 1, X 5⟫ := by
    rw [a3, a5] at ho5
    rw [hb3, hb5] at ho5
    have : 0 < r ^ 2 * (cosU M ⟪X 1, X 3⟫ * (⟪X 5, E2 X⟫ / r) -
        ⟪X 3, E2 X⟫ / r * cosU M ⟪X 1, X 5⟫) := by linarith
    exact pos_of_mul_pos_right this (by positivity)
  have hk : cosU M ⟪X 3, X 5⟫ = cosU M ⟪X 1, X 3⟫ * cosU M ⟪X 1, X 5⟫ +
      ⟪X 3, E2 X⟫ / r * (⟪X 5, E2 X⟫ / r) := by
    have h3 : ⟪X 3, E1 X⟫ * ⟪X 5, E1 X⟫ + ⟪X 3, E2 X⟫ * ⟪X 5, E2 X⟫ + M * M = ⟪X 3, X 5⟫ := by
      have hQ := LinearIsometryEquiv.inner_map_map (frameO he1 (hX 0) he13) (X 3) (X 5)
      rw [frameO_apply, frameO_apply, inner_xyz, real_inner_comm (X 0) (X 3),
        real_inner_comm (X 0) (X 5), e03, e05] at hQ
      exact hQ
    rw [a3, a5] at h3
    show (⟪X 3, X 5⟫ - M ^ 2) / (1 - M ^ 2) = _
    rw [← h3, ← hr2]
    field_simp
    ring
  have hpolar : ∀ a, polar M a = xyz (r * Real.cos a) (r * Real.sin a) M := fun a => by
    rw [polar_eq, ← hr]
  obtain ⟨cw0, sw0⟩ := angle_one h33 hs3
  rw [hk] at *
  obtain ⟨cw01, sw01⟩ := angle_add h33 h55 hs3 hdet
  refine ⟨?_, ?_, ?_, ?_, hs3, rfl, h33, hdet⟩
  · unfold cooQ
    rw [real_inner_comm (E1 X) (X 0), he13,
      show ⟪X 0, E2 X⟫ = 0 from inner_cross_self_left _ _, hunit 0]
  · unfold cooQ
    rw [a1, b1, real_inner_comm (X 0) (X 1), e01, hpolar, Real.cos_zero, Real.sin_zero]
    simp
  · unfold cooQ
    rw [a3, real_inner_comm (X 0) (X 3), e03, hpolar, cw0, sw0, ← hb3]
  · unfold cooQ
    rw [a5, real_inner_comm (X 0) (X 5), e05, hpolar, cw01, sw01, ← hb5]

end upper

section rep
variable {M : ℝ} {X : Points 7} (hX : ∀ i, ‖X i‖ = 1) (hinj : Function.Injective X)
  (hM0 : 0 < M) (hM1 : M < 1)
  (e01 : ⟪X 0, X 1⟫ = M) (e03 : ⟪X 0, X 3⟫ = M) (e05 : ⟪X 0, X 5⟫ = M)
  (e12 : ⟪X 1, X 2⟫ = M) (e23 : ⟪X 2, X 3⟫ = M) (e34 : ⟪X 3, X 4⟫ = M)
  (e45 : ⟪X 4, X 5⟫ = M) (e56 : ⟪X 5, X 6⟫ = M) (e16 : ⟪X 1, X 6⟫ = M)
  (ho3 : 0 < ⟪X 3, E2 X⟫) (ho5 : 0 < ⟪X 3, E1 X⟫ * ⟪X 5, E2 X⟫ - ⟪X 3, E2 X⟫ * ⟪X 5, E1 X⟫)
  (hc3 : |cosU M ⟪X 1, X 3⟫| < 1) (hc5 : |cosU M ⟪X 3, X 5⟫| < 1)
  (hω : Real.pi < Real.arccos (cosU M ⟪X 1, X 3⟫) + Real.arccos (cosU M ⟪X 3, X 5⟫))
include hX hinj hM0 hM1 e01 e03 e05 e12 e23 e34 e45 e56 e16 ho3 ho5 hc3 hc5 hω

/-- 九条等式与两个定向条件下，点组全等于 `gapPoints`。 -/
theorem gap_rep : shape X = shape (gapPoints M (gapZ M X)) := by
  obtain ⟨q0, q1, q3, q5, -⟩ := upper_rep hX hM0 hM1 e01 e03 e05 ho3 ho5
  have he1 := E1_norm hX hM0 hM1 e01
  have he13 := E1_perp hX e01
  set Q := frameO he1 (hX 0) he13 with hQ
  have hQx : ∀ x, Q x = cooQ X x := fun x => rfl
  rw [← hQx] at q0 q1 q3 q5
  have hQi : ∀ i j, ⟪Q (X i), Q (X j)⟫ = ⟪X i, X j⟫ := fun i j =>
    LinearIsometryEquiv.inner_map_map Q _ _
  set ω0 := Real.arccos (cosU M ⟪X 1, X 3⟫) with hω0
  set ω1 := Real.arccos (cosU M ⟪X 3, X 5⟫) with hω1
  obtain ⟨w0p, w0π⟩ := arccos_mem hc3
  obtain ⟨w1p, w1π⟩ := arccos_mem hc5
  have hne : ∀ l : Fin 7, l ≠ 0 → Q (X l) ≠ xyz 0 0 1 := by
    intro l hl h
    rw [← q0] at h
    exact hl (hinj (Q.injective h))
  have ci : ∀ i j, ⟪X i, X j⟫ = M → ⟪Q (X j), Q (X i)⟫ = M := fun i j h => by
    rw [hQi, real_inner_comm, h]
  have hn : ∀ l, ‖Q (X l)‖ = 1 := fun l => by rw [LinearIsometryEquiv.norm_map, hX l]
  have q2 : Q (X 2) = polar (-(gapDepth M ω0)) (0 + ω0 / 2) := by
    apply lower_pt hM0 hM1 w0p w0π (hn 2) (hne 2 (by decide))
    · rw [← q1]; exact ci 1 2 e12
    · rw [zero_add, ← q3]; exact ci 3 2 (by rw [real_inner_comm]; exact e23)
  have q4 : Q (X 4) = polar (-(gapDepth M ω1)) (ω0 + ω1 / 2) := by
    apply lower_pt hM0 hM1 w1p w1π (hn 4) (hne 4 (by decide))
    · rw [← q3]; exact ci 3 4 e34
    · rw [← q5]; exact ci 5 4 (by rw [real_inner_comm]; exact e45)
  set ω2 := 2 * Real.pi - ω0 - ω1 with hω2
  have w2p : 0 < ω2 := by rw [hω2]; linarith
  have w2π : ω2 < Real.pi := by rw [hω2]; linarith
  have q6 : Q (X 6) = polar (-(gapDepth M ω2)) (ω0 + ω1 + ω2 / 2) := by
    apply lower_pt hM0 hM1 w2p w2π (hn 6) (hne 6 (by decide))
    · rw [← q5]; exact ci 5 6 e56
    · have e : ω0 + ω1 + ω2 = 0 + 2 * Real.pi := by rw [hω2]; ring
      rw [e, polar_add_two_pi, ← q1]; exact ci 1 6 e16
  have z0 : 2 * Real.pi / 3 + gapZ M X 0 = ω0 := by
    show 2 * Real.pi / 3 + (Real.arccos (cosU M ⟪X 1, X 3⟫) - 2 * Real.pi / 3) = ω0; ring
  have z1 : 2 * Real.pi / 3 + gapZ M X 1 = ω1 := by
    show 2 * Real.pi / 3 + (Real.arccos (cosU M ⟪X 3, X 5⟫) - 2 * Real.pi / 3) = ω1; ring
  have z2 : 2 * Real.pi / 3 + gapZ M X 2 = ω2 := by
    show 2 * Real.pi / 3 + (2 * Real.pi - Real.arccos (cosU M ⟪X 1, X 3⟫) -
      Real.arccos (cosU M ⟪X 3, X 5⟫) - 2 * Real.pi / 3) = ω2
    ring
  refine (shape_of_pts Q (Equiv.refl _) fun i => ?_).symm
  simp only [Equiv.refl_apply]
  rcases fin7_cases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [q0]; simp [gapPoints]
  · rw [q1]; simp [gapPoints]
  · rw [q2, zero_add]; simp only [gapPoints]; simp [z0]
  · rw [q3]; simp only [gapPoints]; simp [z0]
  · rw [q4]; simp only [gapPoints]; simp [z0, z1]
  · rw [q5]; simp only [gapPoints]; simp [z0, z1]
  · rw [q6]; simp only [gapPoints]; simp [z0, z1, z2]

end rep

end Sphere.Work.M522
