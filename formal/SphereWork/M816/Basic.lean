import SphereTasks.Part2
import SphereTasks.Part8AB
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# M816：坐标、叉积、下标配对与能量的重标号

坐标内积公式、叉积及其正交性改编自已合并的 M811 与 M804 辅助文件；
反射给出的下标对合、三对下标与唯一固定下标的单射性、反射的基本性质改编自已合并的
M804 辅助文件。另加：`J x = u × x` 在镜面内是转动九十度，单位法向下的三维展开，
能量在下标置换下不变，以及标准排列 `canon` 的能量表。
-/

noncomputable section
open scoped RealInnerProductSpace

namespace Sphere.Work.M816
open Sphere Sphere.Tasks

/-! ## 坐标 -/

theorem xyz_apply0 (a b c : ℝ) : xyz a b c 0 = a := rfl
theorem xyz_apply1 (a b c : ℝ) : xyz a b c 1 = b := rfl
theorem xyz_apply2 (a b c : ℝ) : xyz a b c 2 = c := rfl

theorem ip (x y : E) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_succ, add_assoc, mul_comm]

theorem xyz_eta (p : E) : p = xyz (p 0) (p 1) (p 2) := by
  ext k; fin_cases k <;> rfl

theorem ext3 {v w : E} (h0 : v 0 = w 0) (h1 : v 1 = w 1) (h2 : v 2 = w 2) : v = w := by
  rw [xyz_eta v, xyz_eta w, h0, h1, h2]

/-! ## 叉积 -/

/-- 叉积。 -/
def cross (u f : E) : E :=
  xyz (u 1 * f 2 - u 2 * f 1) (u 2 * f 0 - u 0 * f 2) (u 0 * f 1 - u 1 * f 0)

theorem cross_u (u f : E) : ⟪cross u f, u⟫ = 0 := by
  rw [ip]; simp only [cross, xyz_apply0, xyz_apply1, xyz_apply2]; ring

theorem cross_f (u f : E) : ⟪cross u f, f⟫ = 0 := by
  rw [ip]; simp only [cross, xyz_apply0, xyz_apply1, xyz_apply2]; ring

theorem cross_add (u x y : E) : cross u (x + y) = cross u x + cross u y := by
  apply ext3 <;> simp only [cross, xyz_apply0, xyz_apply1, xyz_apply2, PiLp.add_apply] <;> ring

theorem cross_sub (u x y : E) : cross u (x - y) = cross u x - cross u y := by
  apply ext3 <;> simp only [cross, xyz_apply0, xyz_apply1, xyz_apply2, PiLp.sub_apply] <;> ring

theorem cross_smul (u x : E) (c : ℝ) : cross u (c • x) = c • cross u x := by
  apply ext3 <;>
    simp only [cross, xyz_apply0, xyz_apply1, xyz_apply2, PiLp.smul_apply, smul_eq_mul] <;> ring

theorem cross_inner (u x y : E) : ⟪cross u x, y⟫ = -⟪x, cross u y⟫ := by
  rw [ip, ip]; simp only [cross, xyz_apply0, xyz_apply1, xyz_apply2]; ring

theorem cross_cross {u x : E} (hu : ⟪u, u⟫ = 1) (hx : ⟪x, u⟫ = 0) :
    cross u (cross u x) = -x := by
  rw [ip] at hu hx
  apply ext3 <;> simp only [cross, xyz_apply0, xyz_apply1, xyz_apply2, PiLp.neg_apply]
  · linear_combination (-x 0) * hu + u 0 * hx
  · linear_combination (-x 1) * hu + u 1 * hx
  · linear_combination (-x 2) * hu + u 2 * hx

theorem cross_norm {u x : E} (hu : ⟪u, u⟫ = 1) (hx : ⟪x, u⟫ = 0) :
    ⟪cross u x, cross u x⟫ = ⟪x, x⟫ := by
  rw [ip, ip]; rw [ip] at hu hx
  simp only [cross, xyz_apply0, xyz_apply1, xyz_apply2]
  linear_combination (x 0 * x 0 + x 1 * x 1 + x 2 * x 2) * hu -
    (x 0 * u 0 + x 1 * u 1 + x 2 * u 2) * hx

/-- 镜面内的单位法向展开：`(m, u × m, u)` 两两正交且 `‖u × m‖ = ‖m‖`。 -/
theorem frame_expand {u m : E} (hu : ⟪u, u⟫ = 1) (hm : ⟪m, u⟫ = 0) (z : E) :
    ⟪m, m⟫ • z = ⟪z, m⟫ • m + ⟪z, cross u m⟫ • cross u m + (⟪m, m⟫ * ⟪z, u⟫) • u := by
  rw [ip m m, ip z m, ip z (cross u m), ip z u]
  rw [ip] at hu hm
  apply ext3 <;>
    simp only [cross, xyz_apply0, xyz_apply1, xyz_apply2, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul]
  · linear_combination (m 0 * m 1 * z 1 + m 0 * m 2 * z 2 - m 1 ^ 2 * z 0 - m 2 ^ 2 * z 0) * hu +
      (-m 0 * u 0 * z 0 - m 0 * u 1 * z 1 - m 0 * u 2 * z 2 - m 1 * u 0 * z 1 + m 1 * u 1 * z 0 -
        m 2 * u 0 * z 2 + m 2 * u 2 * z 0) * hm
  · linear_combination (-m 0 ^ 2 * z 1 + m 0 * m 1 * z 0 + m 1 * m 2 * z 2 - m 2 ^ 2 * z 1) * hu +
      (m 0 * u 0 * z 1 - m 0 * u 1 * z 0 - m 1 * u 0 * z 0 - m 1 * u 1 * z 1 - m 1 * u 2 * z 2 -
        m 2 * u 1 * z 2 + m 2 * u 2 * z 1) * hm
  · linear_combination (-m 0 ^ 2 * z 2 + m 0 * m 2 * z 0 - m 1 ^ 2 * z 2 + m 1 * m 2 * z 1) * hu +
      (m 0 * u 0 * z 2 - m 0 * u 2 * z 0 + m 1 * u 1 * z 2 - m 1 * u 2 * z 1 - m 2 * u 0 * z 0 -
        m 2 * u 1 * z 1 - m 2 * u 2 * z 2) * hm

/-- 正交标架下的内积展开。 -/
theorem parseval (f w u : E) (hff : ⟪f, f⟫ = 1) (hww : ⟪w, w⟫ = 1) (huu : ⟪u, u⟫ = 1)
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

theorem exists_perp (n : E) : ∃ p : E, ⟪p, p⟫ = 1 ∧ ⟪n, p⟫ = 0 := by
  by_cases h0 : n 0 ^ 2 + n 1 ^ 2 = 0
  · have a0 : n 0 = 0 := by nlinarith [sq_nonneg (n 0), sq_nonneg (n 1)]
    have a1 : n 1 = 0 := by nlinarith [sq_nonneg (n 0), sq_nonneg (n 1)]
    refine ⟨xyz 1 0 0, ?_, ?_⟩
    · rw [ip]; simp only [xyz_apply0, xyz_apply1, xyz_apply2]; ring
    · rw [ip]; simp only [xyz_apply0, xyz_apply1, xyz_apply2, a0, a1]; ring
  · have hpos : 0 < n 0 ^ 2 + n 1 ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm h0)
    obtain ⟨t, ht⟩ : ∃ t, Real.sqrt (n 0 ^ 2 + n 1 ^ 2) = t := ⟨_, rfl⟩
    have ht2 : t ^ 2 = n 0 ^ 2 + n 1 ^ 2 := by rw [← ht]; exact Real.sq_sqrt hpos.le
    have ht0 : 0 < t := by rw [← ht]; exact Real.sqrt_pos.mpr hpos
    refine ⟨xyz (-n 1 / t) (n 0 / t) 0, ?_, ?_⟩
    · rw [ip]; simp only [xyz_apply0, xyz_apply1, xyz_apply2]
      field_simp
      linarith
    · rw [ip]; simp only [xyz_apply0, xyz_apply1, xyz_apply2]
      field_simp
      ring

/-- 单位向量 `u` 补成正交标架。 -/
theorem frame_of (u : E) (hu : ⟪u, u⟫ = 1) :
    ∃ p q : E, ⟪p, p⟫ = 1 ∧ ⟪q, q⟫ = 1 ∧ ⟪p, q⟫ = 0 ∧ ⟪p, u⟫ = 0 ∧ ⟪q, u⟫ = 0 := by
  obtain ⟨p, hp, hup⟩ := exists_perp u
  have hself : ⟪cross u p, cross u p⟫ = 1 := by
    rw [cross_norm hu (by rw [real_inner_comm]; exact hup), hp]
  refine ⟨p, cross u p, hp, hself, ?_, ?_, cross_u u p⟩
  · rw [real_inner_comm]; exact cross_f u p
  · rw [real_inner_comm]; exact hup

/-- 镜面内三个向量的 Gram 行列式为零。 -/
theorem gram_planar {u x y z : E} (hu : ⟪u, u⟫ = 1) (hx : ⟪x, u⟫ = 0) (hy : ⟪y, u⟫ = 0)
    (hz : ⟪z, u⟫ = 0) :
    ⟪x, x⟫ * ⟪y, y⟫ * ⟪z, z⟫ + 2 * ⟪x, y⟫ * ⟪y, z⟫ * ⟪x, z⟫ - ⟪x, x⟫ * ⟪y, z⟫ ^ 2 -
      ⟪y, y⟫ * ⟪x, z⟫ ^ 2 - ⟪z, z⟫ * ⟪x, y⟫ ^ 2 = 0 := by
  obtain ⟨a, b, ha, hb, hab, hau, hbu⟩ := frame_of u hu
  have P := parseval a b u ha hb hu hab hau hbu
  rw [P x x, P y y, P z z, P x y, P y z, P x z, hx, hy, hz]
  ring

/-! ## 反射 -/

theorem refl_inner_u (u x : E) (hu : ⟪u, u⟫ = 1) : ⟪reflection u x, u⟫ = -⟪x, u⟫ := by
  rw [reflection, inner_sub_left, real_inner_smul_left, hu]; ring

theorem refl_inner_perp (u x y : E) (hy : ⟪u, y⟫ = 0) : ⟪reflection u x, y⟫ = ⟪x, y⟫ := by
  rw [reflection, inner_sub_left, real_inner_smul_left, hy]; ring

theorem refl_invol (u : E) (hu : ⟪u, u⟫ = 1) (x : E) : reflection u (reflection u x) = x := by
  have h := refl_inner_u u x hu
  conv_lhs => rw [reflection, h]
  rw [reflection]
  simp only [mul_neg, neg_smul, sub_neg_eq_add, sub_add_cancel]

theorem refl_fix_iff (u x : E) (hu : ⟪u, u⟫ = 1) : reflection u x = x ↔ ⟪x, u⟫ = 0 := by
  constructor
  · intro h
    have := refl_inner_u u x hu
    rw [h] at this
    linarith
  · intro h
    rw [reflection, h, mul_zero, zero_smul, sub_zero]

/-! ## 下标配对 -/

theorem index_of_preserves (X : Points 7) (g : E → E) (hp : Preserves X g) :
    ∃ τ : Fin 7 → Fin 7, ∀ i, X (τ i) = g (X i) := by
  have hmem (i : Fin 7) : ∃ j, X j = g (X i) := by
    have : g (X i) ∈ Set.range X := by rw [← hp]; exact ⟨X i, ⟨i, rfl⟩, rfl⟩
    exact this
  choose τ hτ using hmem
  exact ⟨τ, hτ⟩

theorem invol_of {X : Points 7} (hX : Function.Injective X) {g : E → E}
    (hg : ∀ x, g (g x) = x) {τ : Fin 7 → Fin 7} (hτ : ∀ i, X (τ i) = g (X i)) :
    Function.Involutive τ := by
  intro i
  apply hX
  rw [hτ, hτ, hg]

def Sep (τ : Fin 7 → Fin 7) (x y : Fin 7) : Prop := x ≠ y ∧ x ≠ τ y

theorem Sep.swap_left {τ : Fin 7 → Fin 7} (hτ : Function.Involutive τ) {x y : Fin 7}
    (h : Sep τ x y) : Sep τ (τ x) y :=
  ⟨fun e => h.2 (by rw [← e, hτ]), fun e => h.1 (hτ.injective e)⟩

theorem Sep.swap_right {τ : Fin 7 → Fin 7} (hτ : Function.Involutive τ) {x y : Fin 7}
    (h : Sep τ x y) : Sep τ x (τ y) :=
  ⟨h.2, fun e => h.1 (by rw [e, hτ])⟩

theorem Sep.of_rep {τ : Fin 7 → Fin 7} (hτ : Function.Involutive τ) {x y x' y' : Fin 7}
    (h : Sep τ x y) (hx : x' = x ∨ x' = τ x) (hy : y' = y ∨ y' = τ y) : Sep τ x' y' := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact h
  · exact h.swap_right hτ
  · exact h.swap_left hτ
  · exact (h.swap_left hτ).swap_right hτ

theorem exists_not_mem (s : Finset (Fin 7)) (hs : s.card < 7) : ∃ x, x ∉ s := by
  by_contra h
  push Not at h
  have : (Finset.univ : Finset (Fin 7)) ⊆ s := fun x _ => h x
  have := Finset.card_le_card this
  simp at this
  omega

theorem exists_pairs (τ : Fin 7 → Fin 7) (hτ : Function.Involutive τ) (i0 : Fin 7) :
    ∃ a b c : Fin 7, a ≠ i0 ∧ b ≠ i0 ∧ c ≠ i0 ∧ Sep τ a b ∧ Sep τ a c ∧ Sep τ b c := by
  classical
  obtain ⟨a, ha⟩ := exists_not_mem {i0} (by simp)
  obtain ⟨b, hb⟩ := exists_not_mem {i0, a, τ a}
    (lt_of_le_of_lt (Finset.card_le_three) (by norm_num))
  obtain ⟨c, hc⟩ := exists_not_mem {i0, a, τ a, b, τ b} (lt_of_le_of_lt
    (Finset.card_insert_le _ _ |>.trans (Nat.succ_le_succ (Finset.card_le_four))) (by norm_num))
  simp only [Finset.mem_singleton, Finset.mem_insert, not_or] at ha hb hc
  refine ⟨a, b, c, ha, hb.1, hc.1, ⟨fun e => hb.2.1 e.symm, fun e => hb.2.2 (by rw [e, hτ])⟩,
    ⟨fun e => hc.2.1 e.symm, fun e => hc.2.2.1 (by rw [e, hτ])⟩,
    ⟨fun e => hc.2.2.2.1 e.symm, fun e => hc.2.2.2.2 (by rw [e, hτ])⟩⟩

/-- 唯一不动点与三对点组成全部七个下标。 -/
theorem G_inj (τ : Fin 7 → Fin 7) (hτ : Function.Involutive τ) (i0 : Fin 7)
    (hfix : ∀ i, τ i = i ↔ i = i0) {a b c : Fin 7} (ha : a ≠ i0) (hb : b ≠ i0) (hc : c ≠ i0)
    (hab : Sep τ a b) (hac : Sep τ a c) (hbc : Sep τ b c) :
    Function.Injective ![i0, a, τ a, b, τ b, c, τ c] := by
  have hi0 : τ i0 = i0 := (hfix i0).mpr rfl
  have nf (x : Fin 7) (hx : x ≠ i0) : τ x ≠ x := fun e => hx ((hfix x).mp e)
  have ni (x : Fin 7) (hx : x ≠ i0) : τ x ≠ i0 := fun e => hx (by rw [← hτ x, e, hi0])
  have s1 (x y : Fin 7) (h : Sep τ x y) : τ x ≠ y := fun e => h.2 (by rw [← e, hτ])
  have s2 (x y : Fin 7) (h : Sep τ x y) : τ x ≠ τ y := fun e => h.1 (hτ.injective e)
  have d01 := ha.symm
  have d02 := (ni a ha).symm
  have d03 := hb.symm
  have d04 := (ni b hb).symm
  have d05 := hc.symm
  have d06 := (ni c hc).symm
  have d12 := (nf a ha).symm
  have d13 := hab.1
  have d14 := hab.2
  have d15 := hac.1
  have d16 := hac.2
  have d23 := s1 a b hab
  have d24 := s2 a b hab
  have d25 := s1 a c hac
  have d26 := s2 a c hac
  have d34 := (nf b hb).symm
  have d35 := hbc.1
  have d36 := hbc.2
  have d45 := s1 b c hbc
  have d46 := s2 b c hbc
  have d56 := (nf c hc).symm
  intro x y hxy
  fin_cases x <;> fin_cases y <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] at hxy <;>
    first
    | rfl
    | (exfalso; first
        | exact d01 hxy | exact d02 hxy | exact d03 hxy | exact d04 hxy | exact d05 hxy
        | exact d06 hxy | exact d12 hxy | exact d13 hxy | exact d14 hxy | exact d15 hxy
        | exact d16 hxy | exact d23 hxy | exact d24 hxy | exact d25 hxy | exact d26 hxy
        | exact d34 hxy | exact d35 hxy | exact d36 hxy | exact d45 hxy | exact d46 hxy
        | exact d56 hxy
        | exact d01 hxy.symm | exact d02 hxy.symm | exact d03 hxy.symm | exact d04 hxy.symm
        | exact d05 hxy.symm | exact d06 hxy.symm | exact d12 hxy.symm | exact d13 hxy.symm
        | exact d14 hxy.symm | exact d15 hxy.symm | exact d16 hxy.symm | exact d23 hxy.symm
        | exact d24 hxy.symm | exact d25 hxy.symm | exact d26 hxy.symm | exact d34 hxy.symm
        | exact d35 hxy.symm | exact d36 hxy.symm | exact d45 hxy.symm | exact d46 hxy.symm
        | exact d56 hxy.symm)

/-! ## 能量与重标号 -/

theorem energy_split {n : ℕ} (K : E → E → ℝ) (hK : ∀ x y, K x y = K y x) (X : Points n) :
    ∑ i, ∑ j, K (X i) (X j) = 2 * Energy K X + ∑ i, K (X i) (X i) := by
  have hsplit : ∀ i j : Fin n, K (X i) (X j) =
      (if i < j then K (X i) (X j) else 0) + (if j < i then K (X j) (X i) else 0) +
        (if i = j then K (X i) (X i) else 0) := by
    intro i j
    rcases lt_trichotomy i j with h | h | h
    · simp [h, h.ne, not_lt.mpr h.le]
    · subst h; simp
    · simp [h, h.ne', not_lt.mpr h.le, hK]
  have h1 : ∑ i, ∑ j, (if j < i then K (X j) (X i) else 0) = Energy K X := by
    rw [Finset.sum_comm]
    simp only [Energy, Finset.sum_filter]
  have h2 : ∑ i, ∑ j, (if i < j then K (X i) (X j) else 0) = Energy K X := by
    simp only [Energy, Finset.sum_filter]
  have h3 : ∑ i : Fin n, ∑ j : Fin n, (if i = j then K (X i) (X i) else 0) =
      ∑ i, K (X i) (X i) := by
    simp
  calc ∑ i, ∑ j, K (X i) (X j)
      = ∑ i, ∑ j, ((if i < j then K (X i) (X j) else 0) +
          (if j < i then K (X j) (X i) else 0) + (if i = j then K (X i) (X i) else 0)) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hsplit i j
    _ = 2 * Energy K X + ∑ i, K (X i) (X i) := by
        simp only [Finset.sum_add_distrib, h1, h2, h3]; ring

theorem energy_perm {n : ℕ} (K : E → E → ℝ) (hK : ∀ x y, K x y = K y x) (X : Points n)
    (σ : Equiv.Perm (Fin n)) : Energy K (X ∘ σ) = Energy K X := by
  have a := energy_split K hK (X ∘ σ)
  have b := energy_split K hK X
  have c : ∑ i, ∑ j, K ((X ∘ σ) i) ((X ∘ σ) j) = ∑ i, ∑ j, K (X i) (X j) := by
    simp only [Function.comp]
    rw [Equiv.sum_comp σ (fun i => ∑ j, K (X i) (X (σ j)))]
    exact Finset.sum_congr rfl fun i _ => Equiv.sum_comp σ (fun j => K (X i) (X j))
  have d : ∑ i, K ((X ∘ σ) i) ((X ∘ σ) i) = ∑ i, K (X i) (X i) :=
    Equiv.sum_comp σ (fun i => K (X i) (X i))
  linarith

theorem dot_symm (f : ℝ → ℝ) (x y : E) : dot f x y = dot f y x := by
  simp only [dot, real_inner_comm]

theorem energy7 (K : E → E → ℝ) (Y : Points 7) : Energy K Y =
    K (Y 0) (Y 1) + K (Y 0) (Y 2) + K (Y 0) (Y 3) + K (Y 0) (Y 4) + K (Y 0) (Y 5) +
    K (Y 0) (Y 6) + K (Y 1) (Y 2) + K (Y 1) (Y 3) + K (Y 1) (Y 4) + K (Y 1) (Y 5) +
    K (Y 1) (Y 6) + K (Y 2) (Y 3) + K (Y 2) (Y 4) + K (Y 2) (Y 5) + K (Y 2) (Y 6) +
    K (Y 3) (Y 4) + K (Y 3) (Y 5) + K (Y 3) (Y 6) + K (Y 4) (Y 5) + K (Y 4) (Y 6) +
    K (Y 5) (Y 6) := by
  simp [Energy, Finset.sum_filter, Fin.sum_univ_seven]
  ring

/-! ## 标准排列 -/

/-- 固定点 `e` 与三对镜像点 `pₖ ± h u`。 -/
def canon (e p1 p2 p3 u : E) (h : ℝ) : Points 7 :=
  ![e, p1 + h • u, p1 + (-h) • u, p2 + h • u, p2 + (-h) • u, p3 + h • u, p3 + (-h) • u]

theorem inner_pm {p q u : E} (hu : ⟪u, u⟫ = 1) (hp : ⟪p, u⟫ = 0) (hq : ⟪q, u⟫ = 0)
    (a b : ℝ) : ⟪p + a • u, q + b • u⟫ = ⟪p, q⟫ + a * b := by
  rw [inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left,
    real_inner_smul_left, real_inner_smul_right, real_inner_smul_right, hu, hp,
    real_inner_comm q u, hq]
  ring

theorem inner_e_pm {e p u : E} (he : ⟪e, u⟫ = 0) (a : ℝ) : ⟪e, p + a • u⟫ = ⟪e, p⟫ := by
  rw [inner_add_right, real_inner_smul_right, he, mul_zero, add_zero]

theorem energy_canon (f : ℝ → ℝ) {e p1 p2 p3 u : E} (h : ℝ) (hu : ⟪u, u⟫ = 1)
    (he : ⟪e, u⟫ = 0) (h1 : ⟪p1, u⟫ = 0) (h2 : ⟪p2, u⟫ = 0) (h3 : ⟪p3, u⟫ = 0) :
    Energy (dot f) (canon e p1 p2 p3 u h) =
      2 * f ⟪e, p1⟫ + 2 * f ⟪e, p2⟫ + 2 * f ⟪e, p3⟫ + f (⟪p1, p1⟫ - h ^ 2) +
      f (⟪p2, p2⟫ - h ^ 2) + f (⟪p3, p3⟫ - h ^ 2) +
      2 * (f (⟪p1, p2⟫ + h ^ 2) + f (⟪p1, p2⟫ - h ^ 2)) +
      2 * (f (⟪p1, p3⟫ + h ^ 2) + f (⟪p1, p3⟫ - h ^ 2)) +
      2 * (f (⟪p2, p3⟫ + h ^ 2) + f (⟪p2, p3⟫ - h ^ 2)) := by
  rw [energy7]
  simp only [dot, canon, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    inner_e_pm he, inner_pm hu h1 h2, inner_pm hu h1 h3, inner_pm hu h2 h3,
    inner_pm hu h1 h1, inner_pm hu h2 h2, inner_pm hu h3 h3]
  ring_nf

end Sphere.Work.M816
