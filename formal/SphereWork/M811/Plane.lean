import SphereWork.M811.Arc

/-!
# M811：平面上的三个三分之一圈

三组水平投影标准化为 `(A_j, B_j)` 后，二设计条件给出两列彼此正交、长度相同，
且都与常向量正交。用方阵的左逆即右逆，行向量两两内积为 `-1/2`、自身为一，
所以三点在单位圆上相差三分之一圈。经过循环重标号与关于第一轴的反射，
可使第零点落在弧 `C ≤ -1/2, S ≤ 0` 上，此时取 `v = -S/(1-C)` 即与设计弧对齐。
-/

noncomputable section
open Real

namespace Sphere.Work.M811
open Sphere Sphere.Tasks

/-! ## 列条件推出行条件 -/

theorem tight_rows (A B : Fin 3 → ℝ) (h0 : A 0 + A 1 + A 2 = 0) (h1 : B 0 + B 1 + B 2 = 0)
    (h2 : A 0 ^ 2 + A 1 ^ 2 + A 2 ^ 2 = 3 / 2) (h3 : B 0 ^ 2 + B 1 ^ 2 + B 2 ^ 2 = 3 / 2)
    (h4 : A 0 * B 0 + A 1 * B 1 + A 2 * B 2 = 0) (j k : Fin 3) :
    A j * A k + B j * B k = if j = k then 1 else -1 / 2 := by
  let N : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun j c => ![A j, B j, 1] c
  let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun c j => ![2 / 3 * A j, 2 / 3 * B j, 1 / 3] c
  have hMN : M * N = 1 := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three, M, N] <;> linarith
  have hNM : N * M = 1 := mul_eq_one_comm.mp hMN
  have e := congrFun (congrFun hNM j) k
  simp only [Matrix.mul_apply, Fin.sum_univ_three, M, N, Matrix.of_apply, Matrix.one_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons] at e
  split_ifs at e ⊢ with hjk
  · linarith
  · linarith

/-! ## 三个三分之一圈的三元组 -/

/-- 逆时针转过三分之一圈。 -/
def rc (c s : ℝ) : ℝ := -c / 2 - √3 / 2 * s
/-- 逆时针转过三分之一圈。 -/
def rs (c s : ℝ) : ℝ := -s / 2 + √3 / 2 * c

/-- 逆时针依次相差三分之一圈的三个单位向量。 -/
def Triple (A B : Fin 3 → ℝ) : Prop :=
  A 0 ^ 2 + B 0 ^ 2 = 1 ∧ A 1 = rc (A 0) (B 0) ∧ B 1 = rs (A 0) (B 0) ∧
    A 2 = rc (A 1) (B 1) ∧ B 2 = rs (A 1) (B 1)

theorem rc_rc (c s : ℝ) : rc (rc c s) (rs c s) = -c / 2 + √3 / 2 * s := by
  simp only [rc, rs]; linear_combination (-c / 4) * sqrt3_sq
theorem rs_rc (c s : ℝ) : rs (rc c s) (rs c s) = -s / 2 - √3 / 2 * c := by
  simp only [rc, rs]; linear_combination (-s / 4) * sqrt3_sq

theorem rot_norm (c s : ℝ) : rc c s ^ 2 + rs c s ^ 2 = c ^ 2 + s ^ 2 := by
  simp only [rc, rs]; linear_combination (c ^ 2 / 4 + s ^ 2 / 4) * sqrt3_sq

/-- 第零、一两点相差三分之一圈，方向两种之一。 -/
theorem ccw_or_cw (a0 b0 a1 b1 : ℝ) (h0 : a0 ^ 2 + b0 ^ 2 = 1) (h1 : a1 ^ 2 + b1 ^ 2 = 1)
    (h01 : a0 * a1 + b0 * b1 = -1 / 2) :
    (a1 = rc a0 b0 ∧ b1 = rs a0 b0) ∨
      (a1 = -a0 / 2 + √3 / 2 * b0 ∧ b1 = -b0 / 2 - √3 / 2 * a0) := by
  set t := a0 * b1 - b0 * a1 with ht
  have t2 : t ^ 2 = 3 / 4 := by
    have : t ^ 2 = (a0 ^ 2 + b0 ^ 2) * (a1 ^ 2 + b1 ^ 2) - (a0 * a1 + b0 * b1) ^ 2 := by ring
    rw [this, h0, h1, h01]; norm_num
  have ea : a1 = -a0 / 2 - t * b0 := by
    have : a1 = a1 * (a0 ^ 2 + b0 ^ 2) := by rw [h0, mul_one]
    rw [this]; linear_combination (a0) * h01
  have eb : b1 = -b0 / 2 + t * a0 := by
    have : b1 = b1 * (a0 ^ 2 + b0 ^ 2) := by rw [h0, mul_one]
    rw [this]; linear_combination (b0) * h01
  have hs : (t - √3 / 2) * (t + √3 / 2) = 0 := by
    linear_combination t2 - (1 / 4 : ℝ) * sqrt3_sq
  rcases mul_eq_zero.mp hs with e | e
  · left
    have tv : t = √3 / 2 := by linarith
    simp only [rc, rs]; rw [tv] at ea eb; exact ⟨ea, eb⟩
  · right
    have tv : t = -(√3 / 2) := by linarith
    rw [tv] at ea eb
    constructor <;> linarith

/-- 逆序重标号：`0 ↦ 0, 1 ↦ 2, 2 ↦ 1`。 -/
def rev : Equiv.Perm (Fin 3) := Equiv.swap 1 2
/-- 循环重标号：`j ↦ j + 1`。 -/
def shift : Equiv.Perm (Fin 3) := finRotate 3

theorem rev0 : rev 0 = 0 := by decide
theorem rev1 : rev 1 = 2 := by decide
theorem rev2 : rev 2 = 1 := by decide
theorem shift0 : shift 0 = 1 := by decide
theorem shift1 : shift 1 = 2 := by decide
theorem shift2 : shift 2 = 0 := by decide

theorem triple_of_tight (A B : Fin 3 → ℝ) (h0 : A 0 + A 1 + A 2 = 0) (h1 : B 0 + B 1 + B 2 = 0)
    (h2 : A 0 ^ 2 + A 1 ^ 2 + A 2 ^ 2 = 3 / 2) (h3 : B 0 ^ 2 + B 1 ^ 2 + B 2 ^ 2 = 3 / 2)
    (h4 : A 0 * B 0 + A 1 * B 1 + A 2 * B 2 = 0) :
    Triple A B ∨ Triple (A ∘ rev) (B ∘ rev) := by
  have r := tight_rows A B h0 h1 h2 h3 h4
  have n0 : A 0 ^ 2 + B 0 ^ 2 = 1 := by have := r 0 0; simp at this; linarith
  have n1 : A 1 ^ 2 + B 1 ^ 2 = 1 := by have := r 1 1; simp at this; linarith
  have i01 : A 0 * A 1 + B 0 * B 1 = -1 / 2 := by have := r 0 1; simpa using this
  rcases ccw_or_cw (A 0) (B 0) (A 1) (B 1) n0 n1 i01 with ⟨ea, eb⟩ | ⟨ea, eb⟩
  · left
    have ea' := ea
    have eb' := eb
    simp only [rc] at ea'
    simp only [rs] at eb'
    refine ⟨n0, ea, eb, ?_, ?_⟩
    · rw [ea, eb, rc_rc]; linarith
    · rw [ea, eb, rs_rc]; linarith
  · right
    simp only [Triple, Function.comp, rev0, rev1, rev2]
    have a2 : A 2 = rc (A 0) (B 0) := by simp only [rc]; linarith
    have b2 : B 2 = rs (A 0) (B 0) := by simp only [rs]; linarith
    refine ⟨n0, a2, b2, ?_, ?_⟩
    · rw [a2, b2, rc_rc]; linarith
    · rw [a2, b2, rs_rc]; linarith

theorem triple_shift {A B : Fin 3 → ℝ} (h : Triple A B) : Triple (A ∘ shift) (B ∘ shift) := by
  obtain ⟨n0, a1, b1, a2, b2⟩ := h
  simp only [Triple, Function.comp, shift0, shift1, shift2]
  refine ⟨by rw [a1, b1, rot_norm, n0], a2, b2, ?_, ?_⟩
  · rw [a2, b2, a1, b1]; simp only [rc, rs]
    linear_combination (-(3 * A 0 / 8 + √3 * B 0 / 8)) * sqrt3_sq
  · rw [a2, b2, a1, b1]; simp only [rc, rs]
    linear_combination (√3 * A 0 / 8 - 3 * B 0 / 8) * sqrt3_sq

theorem triple_conj {A B : Fin 3 → ℝ} (h : Triple A B) :
    Triple (A ∘ rev) (fun j => -(B (rev j))) := by
  obtain ⟨n0, a1, b1, a2, b2⟩ := h
  simp only [Triple, Function.comp, rev0, rev1, rev2]
  refine ⟨by rw [neg_sq]; exact n0, ?_, ?_, ?_, ?_⟩
  · rw [a2, a1, b1, rc_rc]; simp only [rc]; ring
  · rw [b2, a1, b1, rs_rc]; simp only [rs]; ring
  · rw [a2, b2, a1, b1, rc_rc, rs_rc]; simp only [rc]
    linear_combination (A 0 / 4) * sqrt3_sq
  · rw [a2, b2, a1, b1, rc_rc, rs_rc]; simp only [rs]
    linear_combination (-(B 0) / 4) * sqrt3_sq

theorem triple_sums {A B : Fin 3 → ℝ} (h : Triple A B) :
    A 0 + A 1 + A 2 = 0 ∧ A 0 ^ 2 + A 1 ^ 2 + A 2 ^ 2 = 3 / 2 := by
  obtain ⟨n0, a1, b1, a2, b2⟩ := h
  rw [a2, a1, b1, rc_rc]
  constructor
  · simp only [rc]; ring
  · simp only [rc]
    linear_combination (B 0 ^ 2 / 2) * sqrt3_sq + (3 / 2 : ℝ) * n0

theorem exists_low {A B : Fin 3 → ℝ} (h : Triple A B) : ∃ m : Fin 3, A m ≤ -1 / 2 := by
  obtain ⟨s1, s2⟩ := triple_sums h
  by_contra hne
  push Not at hne
  have u (j : Fin 3) : A j ≤ 1 := by
    nlinarith [sq_nonneg (A 0), sq_nonneg (A 1), sq_nonneg (A 2), hne 0, hne 1, hne 2]
  have key : (A 0 + 1 / 2) * (1 - A 0) + (A 1 + 1 / 2) * (1 - A 1) +
      (A 2 + 1 / 2) * (1 - A 2) = 0 := by linear_combination (1 / 2 : ℝ) * s1 - s2
  have t0 : 0 ≤ (A 0 + 1 / 2) * (1 - A 0) := mul_nonneg (by linarith [hne 0]) (by linarith [u 0])
  have t1 : 0 ≤ (A 1 + 1 / 2) * (1 - A 1) := mul_nonneg (by linarith [hne 1]) (by linarith [u 1])
  have t2 : 0 ≤ (A 2 + 1 / 2) * (1 - A 2) := mul_nonneg (by linarith [hne 2]) (by linarith [u 2])
  have z0 : (A 0 + 1 / 2) * (1 - A 0) = 0 := by linarith
  have z1 : (A 1 + 1 / 2) * (1 - A 1) = 0 := by linarith
  have z2 : (A 2 + 1 / 2) * (1 - A 2) = 0 := by linarith
  have e0 : A 0 = 1 := by
    rcases mul_eq_zero.mp z0 with e | e
    · linarith [hne 0]
    · linarith
  have e1 : A 1 = 1 := by
    rcases mul_eq_zero.mp z1 with e | e
    · linarith [hne 1]
    · linarith
  have e2 : A 2 = 1 := by
    rcases mul_eq_zero.mp z2 with e | e
    · linarith [hne 2]
    · linarith
  linarith

/-! ## 与设计弧对齐 -/

theorem arc_point (C S : ℝ) (h : C ^ 2 + S ^ 2 = 1) (hC : C ≤ -1 / 2) (hS : S ≤ 0) :
    ∃ v, arcRange v ∧ cos (ang v 0) = C ∧ sin (ang v 0) = S := by
  have hpos : 0 < 1 - C := by linarith
  set v := -S / (1 - C) with hv
  have v0 : 0 ≤ v := div_nonneg (by linarith) hpos.le
  have hv2 : v ^ 2 * (1 - C) = 1 + C := by
    rw [hv, div_pow, neg_sq]
    field_simp
    linear_combination h
  have one_v : 1 + v ^ 2 = 2 / (1 - C) := by
    field_simp
    linear_combination hv2
  refine ⟨v, ⟨v0, ?_⟩, ?_, ?_⟩
  · -- v ≤ 1/√3
    have s3 : (0 : ℝ) < √3 := Real.sqrt_pos.mpr (by norm_num)
    rw [le_div_iff₀ s3]
    have hv3 : v ^ 2 * 3 ≤ 1 := by
      have : v ^ 2 = (1 + C) / (1 - C) := by field_simp; linear_combination hv2
      rw [this, div_mul_eq_mul_div, div_le_one hpos]
      linarith
    nlinarith [sqrt3_sq, sq_nonneg (v * √3), mul_nonneg v0 s3.le]
  · have e : ang v 0 = 2 * arctan v + π := by simp only [ang]; push_cast; ring
    rw [e, Real.cos_add_pi, Real.cos_two_mul, Real.cos_arctan, div_pow, one_pow,
      Real.sq_sqrt (by positivity), one_v]
    field_simp
    ring
  · have e : ang v 0 = 2 * arctan v + π := by simp only [ang]; push_cast; ring
    rw [e, Real.sin_add_pi, Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
    have hq : √(1 + v ^ 2) ^ 2 = 1 + v ^ 2 := Real.sq_sqrt (by positivity)
    have hq0 : √(1 + v ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    field_simp
    rw [hq, one_v, hv]
    field_simp

theorem triple_arc {A B : Fin 3 → ℝ} (h : Triple A B) {v : ℝ}
    (hc : A 0 = cos (ang v 0)) (hs : B 0 = sin (ang v 0)) :
    ∀ j, A j = cos (ang v j) ∧ B j = sin (ang v j) := by
  obtain ⟨n0, a1, b1, a2, b2⟩ := h
  obtain ⟨c1, s1⟩ := cs1 v
  obtain ⟨c2, s2⟩ := cs2 v
  intro j
  fin_cases j
  · exact ⟨hc, hs⟩
  · refine ⟨?_, ?_⟩
    · change A 1 = cos (ang v 1); rw [a1, c1, hc, hs]; rfl
    · change B 1 = sin (ang v 1); rw [b1, s1, hc, hs]; rfl
  · refine ⟨?_, ?_⟩
    · change A 2 = cos (ang v 2); rw [a2, a1, b1, rc_rc, c2, hc, hs]
    · change B 2 = sin (ang v 2); rw [b2, a1, b1, rs_rc, s2, hc, hs]

/-- 标准化后的投影三元组总能经重标号与反射对齐到设计弧。 -/
theorem classify_tight (A B : Fin 3 → ℝ) (h0 : A 0 + A 1 + A 2 = 0) (h1 : B 0 + B 1 + B 2 = 0)
    (h2 : A 0 ^ 2 + A 1 ^ 2 + A 2 ^ 2 = 3 / 2) (h3 : B 0 ^ 2 + B 1 ^ 2 + B 2 ^ 2 = 3 / 2)
    (h4 : A 0 * B 0 + A 1 * B 1 + A 2 * B 2 = 0) :
    ∃ (τ : Equiv.Perm (Fin 3)) (ε v : ℝ), Sign ε ∧ arcRange v ∧
      ∀ j, A (τ j) = cos (ang v j) ∧ ε * B (τ j) = sin (ang v j) := by
  -- 先化为逆时针三元组
  obtain ⟨τ₀, hτ₀⟩ : ∃ τ₀ : Equiv.Perm (Fin 3), Triple (A ∘ τ₀) (B ∘ τ₀) := by
    rcases triple_of_tight A B h0 h1 h2 h3 h4 with t | t
    · exact ⟨1, t⟩
    · exact ⟨rev, t⟩
  -- 再循环平移，使第零点的第一坐标不超过 -1/2
  obtain ⟨τ₁, hτ₁, low⟩ : ∃ τ₁ : Equiv.Perm (Fin 3), Triple (A ∘ τ₁) (B ∘ τ₁) ∧
      A (τ₁ 0) ≤ -1 / 2 := by
    obtain ⟨m, hm⟩ := exists_low hτ₀
    have t1 := triple_shift hτ₀
    have t2 := triple_shift t1
    fin_cases m
    · exact ⟨τ₀, hτ₀, hm⟩
    · refine ⟨shift.trans τ₀, t1, ?_⟩
      simpa [Function.comp, shift0] using hm
    · refine ⟨shift.trans (shift.trans τ₀), t2, ?_⟩
      simpa [Function.comp, shift0, shift1] using hm
  have n0 := hτ₁.1
  -- 第二坐标非正时直接对齐，否则先作反射
  by_cases hS : B (τ₁ 0) ≤ 0
  · obtain ⟨v, hv, hc, hs⟩ := arc_point (A (τ₁ 0)) (B (τ₁ 0)) n0 low hS
    have ht := triple_arc hτ₁ hc.symm hs.symm
    refine ⟨τ₁, 1, v, Or.inl rfl, hv, fun j => ?_⟩
    obtain ⟨p, q⟩ := ht j
    exact ⟨p, by rw [one_mul]; exact q⟩
  · have hc' := triple_conj hτ₁
    obtain ⟨v, hv, hc, hs⟩ := arc_point (A (τ₁ 0)) (-B (τ₁ 0)) (by rw [neg_sq]; exact n0) low
      (by linarith)
    have ht := triple_arc hc' (by simpa [Function.comp, rev0] using hc.symm)
      (by simpa [Function.comp, rev0] using hs.symm)
    refine ⟨rev.trans τ₁, -1, v, Or.inr rfl, hv, fun j => ?_⟩
    obtain ⟨p, q⟩ := ht j
    exact ⟨p, by rw [neg_one_mul]; exact q⟩

end Sphere.Work.M811
