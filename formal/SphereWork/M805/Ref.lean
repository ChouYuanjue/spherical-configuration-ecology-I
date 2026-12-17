import SphereTasks.Part1A
import SphereTasks.Part8AB
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# M805：八点最优编码的代表

记 `m = jointQ = (√17 - 3)/4`，它满足 `2m² + 3m - 1 = 0`。令 `A = (1 + m)/2`、
`B = m²/A = (1 - 3m)/(1 + m)`，代表取两个四点轨道
`(±√(1-A), 0, √A)`、`(0, ±√(1-A), -√A)` 与 `(0, ±√(1-B), √B)`、`(±√(1-B), 0, -√B)`。
由 `√(AB) = m`、`√((1-A)(1-B)) = 2m`，全部内积为 `m, -A, -3m, -B, 2B - 1`，最大内积为 `m`。
坐标内积公式改编自已合并的 M811、M320 证明（及 M804 的写法）。
-/

noncomputable section
open scoped RealInnerProductSpace

namespace Sphere.Work.M805
open Sphere Sphere.Tasks

/-! ## 常数 -/

theorem sqrt17_sq : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)

theorem sqrt17_bounds : 4.123 < Real.sqrt 17 ∧ Real.sqrt 17 < 4.1232 := by
  have h0 : 0 ≤ Real.sqrt 17 := Real.sqrt_nonneg _
  constructor <;> nlinarith [sqrt17_sq]

theorem jq_quad : 2 * jointQ ^ 2 + 3 * jointQ - 1 = 0 := by
  unfold jointQ; nlinarith [sqrt17_sq]

theorem jq_bounds : 0.28075 < jointQ ∧ jointQ < 0.2808 := by
  unfold jointQ; constructor <;> linarith [sqrt17_bounds.1, sqrt17_bounds.2]

/-- `√(1 - A)`。 -/
def pp : ℝ := Real.sqrt ((1 - jointQ) / 2)
/-- `√A`。 -/
def qq : ℝ := Real.sqrt ((1 + jointQ) / 2)
/-- `√(1 - B)`。 -/
def rr : ℝ := Real.sqrt (4 * jointQ / (1 + jointQ))
/-- `√B`。 -/
def ww : ℝ := Real.sqrt ((1 - 3 * jointQ) / (1 + jointQ))

theorem pp_sq : pp ^ 2 = (1 - jointQ) / 2 := Real.sq_sqrt (by linarith [jq_bounds.2])
theorem qq_sq : qq ^ 2 = (1 + jointQ) / 2 := Real.sq_sqrt (by linarith [jq_bounds.1])
theorem rr_sq : rr ^ 2 = 4 * jointQ / (1 + jointQ) :=
  Real.sq_sqrt (div_nonneg (by linarith [jq_bounds.1]) (by linarith [jq_bounds.1]))
theorem ww_sq : ww ^ 2 = (1 - 3 * jointQ) / (1 + jointQ) :=
  Real.sq_sqrt (div_nonneg (by linarith [jq_bounds.2]) (by linarith [jq_bounds.1]))

theorem pp_pos : 0 < pp := Real.sqrt_pos.mpr (by linarith [jq_bounds.2])
theorem qq_pos : 0 < qq := Real.sqrt_pos.mpr (by linarith [jq_bounds.1])
theorem rr_pos : 0 < rr :=
  Real.sqrt_pos.mpr (div_pos (by linarith [jq_bounds.1]) (by linarith [jq_bounds.1]))
theorem ww_pos : 0 < ww :=
  Real.sqrt_pos.mpr (div_pos (by linarith [jq_bounds.2]) (by linarith [jq_bounds.1]))

theorem jq_ne : (1 + jointQ) ≠ 0 := by linarith [jq_bounds.1]

theorem rr_ww : rr ^ 2 + ww ^ 2 = 1 := by
  rw [rr_sq, ww_sq]; field_simp [jq_ne]; ring

theorem ww_sq' : ww ^ 2 * (1 + jointQ) = 1 - 3 * jointQ := by
  rw [ww_sq]; field_simp [jq_ne]

theorem qq_ww : qq * ww = jointQ := by
  have h : (qq * ww) ^ 2 = jointQ ^ 2 := by
    rw [mul_pow, qq_sq, ww_sq]; field_simp [jq_ne]; linear_combination (-1 : ℝ) * jq_quad
  have h0 : 0 ≤ qq * ww := mul_nonneg qq_pos.le ww_pos.le
  nlinarith [jq_bounds.1]

theorem pp_rr : pp * rr = 2 * jointQ := by
  have h : (pp * rr) ^ 2 = (2 * jointQ) ^ 2 := by
    rw [mul_pow, pp_sq, rr_sq]; field_simp [jq_ne]; linear_combination (-4 * jointQ) * jq_quad
  have h0 : 0 ≤ pp * rr := mul_nonneg pp_pos.le rr_pos.le
  nlinarith [jq_bounds.1]

theorem ww_sq_lin : ww ^ 2 = 4 * jointQ - 1 := by
  rw [ww_sq, div_eq_iff jq_ne]; linear_combination (-2) * jq_quad

theorem ww_bounds : 0.123 < ww ^ 2 ∧ ww ^ 2 < 0.1232 := by
  have h := ww_sq'
  have hb := jq_bounds
  constructor <;> nlinarith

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

theorem norm_xyz_of_sq (x y z : ℝ) (h : x ^ 2 + y ^ 2 + z ^ 2 = 1) : ‖xyz x y z‖ = 1 := by
  have hsq : ‖xyz x y z‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_xyz]; nlinarith
  nlinarith [norm_nonneg (xyz x y z)]

theorem fin8_cases (i : Fin 8) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by
  fin_cases i <;> simp

/-! ## 代表构型 -/

/-- 八点代表：高度 `±√A` 与 `±√B` 的两个四点轨道。 -/
def ref8 : Points 8 :=
  ![xyz pp 0 qq, xyz 0 pp (-qq), xyz (-pp) 0 qq, xyz 0 (-pp) (-qq),
    xyz 0 rr ww, xyz (-rr) 0 (-ww), xyz 0 (-rr) ww, xyz rr 0 (-ww)]

theorem ref0 : ref8 0 = xyz pp 0 qq := rfl
theorem ref1 : ref8 1 = xyz 0 pp (-qq) := rfl
theorem ref2 : ref8 2 = xyz (-pp) 0 qq := rfl
theorem ref3 : ref8 3 = xyz 0 (-pp) (-qq) := rfl
theorem ref4 : ref8 4 = xyz 0 rr ww := rfl
theorem ref5 : ref8 5 = xyz (-rr) 0 (-ww) := rfl
theorem ref6 : ref8 6 = xyz 0 (-rr) ww := rfl
theorem ref7 : ref8 7 = xyz rr 0 (-ww) := rfl

/-- 代表的内积表；`b` 处填 `ww²`。 -/
def refGram (b : ℝ) (i j : Fin 8) : ℝ :=
  (![![1, -((1 + jointQ) / 2), jointQ, -((1 + jointQ) / 2), jointQ, -3 * jointQ, jointQ, jointQ],
    ![-((1 + jointQ) / 2), 1, -((1 + jointQ) / 2), jointQ, jointQ, jointQ, -3 * jointQ, jointQ],
    ![jointQ, -((1 + jointQ) / 2), 1, -((1 + jointQ) / 2), jointQ, jointQ, jointQ, -3 * jointQ],
    ![-((1 + jointQ) / 2), jointQ, -((1 + jointQ) / 2), 1, -3 * jointQ, jointQ, jointQ, jointQ],
    ![jointQ, jointQ, jointQ, -3 * jointQ, 1, -b, 2 * b - 1, -b],
    ![-3 * jointQ, jointQ, jointQ, jointQ, -b, 1, -b, 2 * b - 1],
    ![jointQ, -3 * jointQ, jointQ, jointQ, 2 * b - 1, -b, 1, -b],
    ![jointQ, jointQ, -3 * jointQ, jointQ, -b, 2 * b - 1, -b, 1]] :
    Fin 8 → Fin 8 → ℝ) i j

theorem ip_ref (i j : Fin 8) : ⟪ref8 i, ref8 j⟫ = refGram (ww ^ 2) i j := by
  have p2 := pp_sq
  have q2 := qq_sq
  have r2 := rr_ww
  have a := qq_ww
  have b := pp_rr
  rcases fin8_cases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases fin8_cases j with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp only [ref0, ref1, ref2, ref3, ref4, ref5, ref6, ref7, inner_xyz, refGram] <;>
  simp <;> linarith

theorem ref_norm (i : Fin 8) : ‖ref8 i‖ = 1 := by
  have h := ip_ref i i
  rw [real_inner_self_eq_norm_sq] at h
  have h1 : ‖ref8 i‖ ^ 2 = 1 := by
    rw [h]
    rcases fin8_cases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [refGram]
  nlinarith [norm_nonneg (ref8 i)]

theorem refGram_le (i j : Fin 8) (hij : i ≠ j) : refGram (ww ^ 2) i j ≤ jointQ := by
  have := jq_bounds
  have := ww_bounds
  rcases fin8_cases i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases fin8_cases j with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp [refGram] at hij ⊢ <;> linarith

theorem ref_injective : Function.Injective ref8 := by
  intro i j hij
  by_contra hne
  have h := refGram_le i j hne
  rw [← ip_ref, hij, real_inner_self_eq_norm_sq, ref_norm, one_pow] at h
  linarith [jq_bounds.2]

@[simp] theorem ref_eq_iff (i j : Fin 8) : ref8 i = ref8 j ↔ i = j := ref_injective.eq_iff

theorem ref_config : Configuration ref8 := ⟨ref_injective, ref_norm⟩

theorem ref_maxEq : MaxEq ref8 jointQ := by
  refine ⟨fun i j hij => ?_, ⟨0, 2, by decide, ?_⟩⟩
  · rw [ip_ref]; exact refGram_le i j (ne_of_lt hij)
  · rw [ip_ref]; simp [refGram]

end Sphere.Work.M805
