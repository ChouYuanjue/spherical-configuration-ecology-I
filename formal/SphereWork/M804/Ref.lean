import SphereTasks.Part1A
import SphereTasks.Part8AB
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# M804：七点最优编码的代表

记 `m = τ₇ = (5 - √17)/4`，它满足 `2m² - 5m + 1 = 0`。令 `R = 1 - m`、`h² = (1 - m)/2`、
`s² = 1 - 2m`，代表取北极 `(0,0,1)`、`(0,±h,-R)` 及 `(±s,±h,m)`（两符号独立）。
它的内积都是 `m` 的一次式，最大内积为 `m`；绕竖轴的半转保持它，以 `y = 0` 为镜面的
反射只固定北极。坐标内积公式改编自已合并的 M811、M320 证明。
-/

noncomputable section
open scoped RealInnerProductSpace

namespace Sphere.Work.M804
open Sphere Sphere.Tasks

/-! ## 常数 -/

theorem sqrt17_sq : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)

theorem sqrt17_bounds : 4.123 < Real.sqrt 17 ∧ Real.sqrt 17 < 4.1232 := by
  have h0 : 0 ≤ Real.sqrt 17 := Real.sqrt_nonneg _
  constructor <;> nlinarith [sqrt17_sq]

theorem tau7_quad : 2 * tau7 ^ 2 - 5 * tau7 + 1 = 0 := by
  unfold tau7; nlinarith [sqrt17_sq]

theorem tau7_bounds : 0.2192 < tau7 ∧ tau7 < 0.21925 := by
  unfold tau7; constructor <;> linarith [sqrt17_bounds.1, sqrt17_bounds.2]

theorem tau7_pos : 0 < tau7 := by linarith [tau7_bounds.1]

/-- `y` 坐标 `h = √((1 - m)/2)`。 -/
def hh : ℝ := Real.sqrt ((1 - tau7) / 2)
/-- `x` 坐标 `s = √(1 - 2m)`。 -/
def ss : ℝ := Real.sqrt (1 - 2 * tau7)

theorem hh_sq : hh ^ 2 = (1 - tau7) / 2 :=
  Real.sq_sqrt (by linarith [tau7_bounds.2])
theorem ss_sq : ss ^ 2 = 1 - 2 * tau7 :=
  Real.sq_sqrt (by linarith [tau7_bounds.2])
theorem hh_pos : 0 < hh := Real.sqrt_pos.mpr (by linarith [tau7_bounds.2])
theorem ss_pos : 0 < ss := Real.sqrt_pos.mpr (by linarith [tau7_bounds.2])

/-! ## 坐标 -/

theorem xyz_apply0 (a b c : ℝ) : xyz a b c 0 = a := rfl
theorem xyz_apply1 (a b c : ℝ) : xyz a b c 1 = b := rfl
theorem xyz_apply2 (a b c : ℝ) : xyz a b c 2 = c := rfl

theorem ip (x y : E) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_succ, add_assoc, mul_comm]

theorem inner_xyz (x y z u v w : ℝ) :
    ⟪xyz x y z, xyz u v w⟫ = x * u + y * v + z * w := by
  rw [ip]; rfl

theorem xyz_eta (p : E) : p = xyz (p 0) (p 1) (p 2) := by
  ext k; fin_cases k <;> rfl

theorem xyz_coords {x y z u v w : ℝ} (h : xyz x y z = xyz u v w) :
    x = u ∧ y = v ∧ z = w :=
  ⟨congrArg (fun p : E => p 0) h, congrArg (fun p : E => p 1) h,
    congrArg (fun p : E => p 2) h⟩

theorem norm_xyz_of_sq (x y z : ℝ) (h : x ^ 2 + y ^ 2 + z ^ 2 = 1) : ‖xyz x y z‖ = 1 := by
  have hsq : ‖xyz x y z‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_xyz]; nlinarith
  nlinarith [norm_nonneg (xyz x y z)]

theorem fin7_cases (i : Fin 7) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by
  fin_cases i <;> simp

/-! ## 代表构型 -/

/-- 七点代表：北极、`y` 轴两侧的一对及四个高度为 `m` 的点。 -/
def ref : Points 7 :=
  ![xyz 0 0 1, xyz 0 hh (-(1 - tau7)), xyz 0 (-hh) (-(1 - tau7)), xyz ss hh tau7,
    xyz (-ss) (-hh) tau7, xyz ss (-hh) tau7, xyz (-ss) hh tau7]

theorem ref0 : ref 0 = xyz 0 0 1 := rfl
theorem ref1 : ref 1 = xyz 0 hh (-(1 - tau7)) := rfl
theorem ref2 : ref 2 = xyz 0 (-hh) (-(1 - tau7)) := rfl
theorem ref3 : ref 3 = xyz ss hh tau7 := rfl
theorem ref4 : ref 4 = xyz (-ss) (-hh) tau7 := rfl
theorem ref5 : ref 5 = xyz ss (-hh) tau7 := rfl
theorem ref6 : ref 6 = xyz (-ss) hh tau7 := rfl

/-- 代表的内积表。 -/
def refGram (i j : Fin 7) : ℝ :=
  (![![1, tau7 - 1, tau7 - 1, tau7, tau7, tau7, tau7],
    ![tau7 - 1, 1, tau7, tau7, 2 * tau7 - 1, 2 * tau7 - 1, tau7],
    ![tau7 - 1, tau7, 1, 2 * tau7 - 1, tau7, tau7, 2 * tau7 - 1],
    ![tau7, tau7, 2 * tau7 - 1, 1, 5 * tau7 - 2, tau7, 4 * tau7 - 1],
    ![tau7, 2 * tau7 - 1, tau7, 5 * tau7 - 2, 1, 4 * tau7 - 1, tau7],
    ![tau7, 2 * tau7 - 1, tau7, tau7, 4 * tau7 - 1, 1, 5 * tau7 - 2],
    ![tau7, tau7, 2 * tau7 - 1, 4 * tau7 - 1, tau7, 5 * tau7 - 2, 1]] :
    Fin 7 → Fin 7 → ℝ) i j

theorem ip_ref (i j : Fin 7) : ⟪ref i, ref j⟫ = refGram i j := by
  have q := tau7_quad
  have h2 := hh_sq
  have s2 := ss_sq
  rcases fin7_cases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases fin7_cases j with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp only [ref0, ref1, ref2, ref3, ref4, ref5, ref6, inner_xyz, refGram] <;>
  simp <;> linarith

theorem ref_norm (i : Fin 7) : ‖ref i‖ = 1 := by
  have h := ip_ref i i
  rw [real_inner_self_eq_norm_sq] at h
  have h1 : ‖ref i‖ ^ 2 = 1 := by
    rw [h]; rcases fin7_cases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [refGram]
  nlinarith [norm_nonneg (ref i)]

theorem ref_injective : Function.Injective ref := by
  intro i j hij
  have h := ip_ref i j
  rw [hij, real_inner_self_eq_norm_sq, ref_norm, one_pow] at h
  have := tau7_bounds
  rcases fin7_cases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases fin7_cases j with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  first | rfl | (simp [refGram] at h; linarith)

@[simp] theorem ref_eq_iff (i j : Fin 7) : ref i = ref j ↔ i = j := ref_injective.eq_iff

theorem ref_config : Configuration ref := ⟨ref_injective, ref_norm⟩

theorem refGram_le (i j : Fin 7) (hij : i ≠ j) : refGram i j ≤ tau7 := by
  have := tau7_bounds
  rcases fin7_cases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases fin7_cases j with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp [refGram] at hij ⊢ <;> linarith

theorem ref_maxEq : MaxEq ref tau7 := by
  refine ⟨fun i j hij => ?_, ⟨0, 3, by decide, ?_⟩⟩
  · rw [ip_ref]; exact refGram_le i j (ne_of_lt hij)
  · rw [ip_ref]; simp [refGram]

end Sphere.Work.M804
