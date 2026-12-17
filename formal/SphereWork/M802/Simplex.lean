import SphereWork.M802.Twist
import Mathlib.Tactic.Module

/-!
# M802：正四面体的标架与补集候选点

正四面体顶点 `A i` 两两内积为 `-1/3`，故 `∑ A i = 0`。按符号表 `η` 取
`e_j = (√3/4) ∑ η_ij A_i`，三者构成正交标架，且 `⟪e_j, A_i⟫ = η_ij/√3`。
由此得 `x = (3/4) ∑ ⟪A_i, x⟫ A_i`。M801 给出补集点与各顶点的内积只能是
`±1/√3`（两正两负）或 `1/3, 1/3, 1/3, -1`，于是补集点只能是六个轴端 `±e_j`
或四个反顶点 `-A_l`。
-/

noncomputable section
open scoped RealInnerProductSpace
open Real

namespace Sphere.Work.M802
open Sphere Sphere.Tasks

/-- 符号表：立方体中符号积为正的四个顶点。 -/
def η : Fin 4 → Fin 3 → ℝ := ![![1, 1, 1], ![1, -1, -1], ![-1, 1, -1], ![-1, -1, 1]]

/-- `1/√3`。 -/
def κ : ℝ := (√3)⁻¹

theorem hκ : κ * κ = 1 / 3 := by
  simp only [κ]; rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num

theorem κ_pos : 0 < κ := by simp only [κ]; positivity

theorem sqrt9 : (√9 : ℝ)⁻¹ = 1 / 3 := by
  rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num

section
variable {A : Fin 4 → E}

/-- 正四面体的内积表。 -/
theorem gram (hA : SimplexAt (d := 3) A) (i l : Fin 4) :
    ⟪A i, A l⟫ = if i = l then 1 else -1 / 3 := by
  split_ifs with h
  · subst h; rw [real_inner_self_eq_norm_sq, hA.1]; norm_num
  · rw [hA.2 i l h]; norm_num

theorem simplex_sum (hA : SimplexAt (d := 3) A) : A 0 + A 1 + A 2 + A 3 = 0 := by
  have g := gram hA
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  simp only [inner_add_left, inner_add_right, g]
  norm_num

end

/-! ## 标架下的内积展开 -/

theorem parseval3 (f w u : E) (hff : ⟪f, f⟫ = 1) (hww : ⟪w, w⟫ = 1) (huu : ⟪u, u⟫ = 1)
    (hfw : ⟪f, w⟫ = 0) (hfu : ⟪f, u⟫ = 0) (hwu : ⟪w, u⟫ = 0) (a b : E) :
    ⟪a, b⟫ = ⟪a, f⟫ * ⟪b, f⟫ + ⟪a, w⟫ * ⟪b, w⟫ + ⟪a, u⟫ * ⟪b, u⟫ := by
  let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun r c => ![f c, w c, u c] r
  let Mt : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun c r => ![f c, w c, u c] r
  have hwf : ⟪w, f⟫ = 0 := by rw [real_inner_comm]; exact hfw
  have huf : ⟪u, f⟫ = 0 := by rw [real_inner_comm]; exact hfu
  have huw : ⟪u, w⟫ = 0 := by rw [real_inner_comm]; exact hwu
  have hMM : M * Mt = 1 := by
    ext r s
    rw [ip] at hff hww huu hfw hfu hwu hwf huf huw
    fin_cases r <;> fin_cases s <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three, M, Mt] <;> linarith
  have hMM' : Mt * M = 1 := mul_eq_one_comm.mp hMM
  have key (c d : Fin 3) : f c * f d + w c * w d + u c * u d = if c = d then 1 else 0 := by
    have e := congrFun (congrFun hMM' c) d
    simp only [Matrix.mul_apply, Fin.sum_univ_three, M, Mt, Matrix.of_apply,
      Matrix.one_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] at e
    linarith
  have k00 := key 0 0
  have k01 := key 0 1
  have k02 := key 0 2
  have k10 := key 1 0
  have k11 := key 1 1
  have k12 := key 1 2
  have k20 := key 2 0
  have k21 := key 2 1
  have k22 := key 2 2
  simp only [Fin.isValue, Fin.reduceEq, ite_true, ite_false] at k00 k01 k02 k10 k11 k12 k20 k21 k22
  rw [ip a b, ip a f, ip b f, ip a w, ip b w, ip a u, ip b u]
  linear_combination (-(a 0 * b 0)) * k00 + (-(a 0 * b 1)) * k01 + (-(a 0 * b 2)) * k02 +
    (-(a 1 * b 0)) * k10 + (-(a 1 * b 1)) * k11 + (-(a 1 * b 2)) * k12 +
    (-(a 2 * b 0)) * k20 + (-(a 2 * b 1)) * k21 + (-(a 2 * b 2)) * k22

/-- 标架向量。 -/
def ef (A : Fin 4 → E) (j : Fin 3) : E :=
  (3 * κ / 4) • (η 0 j • A 0 + η 1 j • A 1 + η 2 j • A 2 + η 3 j • A 3)

section
variable {A : Fin 4 → E} (hA : SimplexAt (d := 3) A)
include hA

theorem ef_A (j : Fin 3) (i : Fin 4) : ⟪ef A j, A i⟫ = κ * η i j := by
  have g := gram hA
  have hκ' := hκ
  simp only [ef, real_inner_smul_left, inner_add_left, g]
  fin_cases i <;> fin_cases j <;> simp [η] <;> ring

theorem ef_ef (j k : Fin 3) : ⟪ef A j, ef A k⟫ = if j = k then 1 else 0 := by
  have hκ' := hκ
  have e := ef_A hA j
  conv_lhs => rw [show ef A k = (3 * κ / 4) • (η 0 k • A 0 + η 1 k • A 1 + η 2 k • A 2 +
    η 3 k • A 3) from rfl]
  rw [real_inner_smul_right, inner_add_right, inner_add_right, inner_add_right,
    real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
    e, e, e, e]
  fin_cases j <;> fin_cases k <;> simp [η] <;> linear_combination (3 : ℝ) * hκ'

theorem frame_parseval (a b : E) :
    ⟪a, b⟫ = ⟪a, ef A 0⟫ * ⟪b, ef A 0⟫ + ⟪a, ef A 1⟫ * ⟪b, ef A 1⟫ +
      ⟪a, ef A 2⟫ * ⟪b, ef A 2⟫ := by
  have e := ef_ef hA
  exact parseval3 _ _ _ ((e 0 0).trans (ite_eq_left rfl)) ((e 1 1).trans (ite_eq_left rfl))
    ((e 2 2).trans (ite_eq_left rfl)) ((e 0 1).trans (ite_eq_right (by decide)))
    ((e 0 2).trans (ite_eq_right (by decide))) ((e 1 2).trans (ite_eq_right (by decide))) a b

/-- 由与四个顶点的内积恢复向量。 -/
theorem recon (x : E) :
    x = (3 / 4 : ℝ) • (⟪A 0, x⟫ • A 0 + ⟪A 1, x⟫ • A 1 + ⟪A 2, x⟫ • A 2 + ⟪A 3, x⟫ • A 3) := by
  have g := gram hA
  have hs : ⟪A 0, x⟫ + ⟪A 1, x⟫ + ⟪A 2, x⟫ + ⟪A 3, x⟫ = 0 := by
    rw [← inner_add_left, ← inner_add_left, ← inner_add_left, simplex_sum hA, inner_zero_left]
  set y := x - (3 / 4 : ℝ) • (⟪A 0, x⟫ • A 0 + ⟪A 1, x⟫ • A 1 + ⟪A 2, x⟫ • A 2 + ⟪A 3, x⟫ • A 3)
    with hy
  have yA (k : Fin 4) : ⟪y, A k⟫ = 0 := by
    rw [hy, inner_sub_left, real_inner_smul_left, inner_add_left, inner_add_left, inner_add_left,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
      g, g, g, g, real_inner_comm (A k) x]
    fin_cases k <;> simp <;> linarith
  have ye (j : Fin 3) : ⟪y, ef A j⟫ = 0 := by
    simp only [ef, real_inner_smul_right, inner_add_right, yA]; ring
  have hyy : ⟪y, y⟫ = 0 := by rw [frame_parseval hA, ye, ye, ye]; ring
  have : y = 0 := inner_self_eq_zero.mp hyy
  rw [hy, sub_eq_zero] at this
  exact this

end

/-! ## 十个候选点 -/

/-- 六个轴端与四个反顶点。 -/
def cand (A : Fin 4 → E) : Fin 10 → E :=
  ![ef A 0, ef A 1, ef A 2, -ef A 0, -ef A 1, -ef A 2, -A 0, -A 1, -A 2, -A 3]

/-- 补集中每一点都是十个候选点之一。 -/
theorem classify_point (hM801 : M801) {f : ℝ → ℝ} (hf : Spectrum f) {A : Fin 4 → E}
    (hA : SimplexAt (d := 3) A) {x : E} (hx : ‖x‖ = 1) (hxA : x ∉ Set.range A)
    (hrad : ∃ c : ℝ, (∑ i, deriv f ⟪A i, x⟫ • A i) = c • x) : ∃ c : Fin 10, x = cand A c := by
  obtain ⟨k, hk2, hk3, hpat⟩ := hM801 3 A x f (by norm_num) hA hx hxA hf hrad
  have hs : ⟪A 0, x⟫ + ⟪A 1, x⟫ + ⟪A 2, x⟫ + ⟪A 3, x⟫ = 0 := by
    rw [← inner_add_left, ← inner_add_left, ← inner_add_left, simplex_sum hA, inner_zero_left]
  have hr := recon hA x
  have hsum := simplex_sum hA
  have kp : 0 < (√3 : ℝ)⁻¹ := by positivity
  interval_cases k
  · norm_num at hpat
    rcases hpat 0 with h0 | h0 <;> rcases hpat 1 with h1 | h1 <;>
      rcases hpat 2 with h2 | h2 <;> rcases hpat 3 with h3 | h3 <;>
      first
      | (exfalso; rw [h0, h1, h2, h3] at hs; linarith)
      | exact ⟨0, by rw [hr, h0, h1, h2, h3]; simp [cand, ef, η, κ]; module⟩
      | exact ⟨1, by rw [hr, h0, h1, h2, h3]; simp [cand, ef, η, κ]; module⟩
      | exact ⟨2, by rw [hr, h0, h1, h2, h3]; simp [cand, ef, η, κ]; module⟩
      | exact ⟨3, by rw [hr, h0, h1, h2, h3]; simp [cand, ef, η, κ]; module⟩
      | exact ⟨4, by rw [hr, h0, h1, h2, h3]; simp [cand, ef, η, κ]; module⟩
      | exact ⟨5, by rw [hr, h0, h1, h2, h3]; simp [cand, ef, η, κ]; module⟩
  · norm_num at hpat
    simp only [sqrt9] at hpat
    rcases hpat 0 with h0 | h0 <;> rcases hpat 1 with h1 | h1 <;>
      rcases hpat 2 with h2 | h2 <;> rcases hpat 3 with h3 | h3 <;>
      first
      | (exfalso; rw [h0, h1, h2, h3] at hs; linarith)
      | exact ⟨6, by rw [hr, h0, h1, h2, h3]; simp [cand]
                     linear_combination (norm := module) (1 / 4 : ℝ) • hsum⟩
      | exact ⟨7, by rw [hr, h0, h1, h2, h3]; simp [cand]
                     linear_combination (norm := module) (1 / 4 : ℝ) • hsum⟩
      | exact ⟨8, by rw [hr, h0, h1, h2, h3]; simp [cand]
                     linear_combination (norm := module) (1 / 4 : ℝ) • hsum⟩
      | exact ⟨9, by rw [hr, h0, h1, h2, h3]; simp [cand]
                     linear_combination (norm := module) (1 / 4 : ℝ) • hsum⟩

end Sphere.Work.M802
