import SphereWork.M550.Curve
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# M550：曲线函数 `curveU M v - v` 的单调性

`g M v = curveU M v - v` 在编码点附近对 `v` 的导数接近 `-1`，故在 `[0, η)` 上严格递减。
本文件取自本人在 PR #820（M538）中的同名文件（只保留严格单调性）。
-/

noncomputable section
open Filter Topology

namespace Sphere.Work.M550
open Sphere Sphere.Tasks

/-- `g M v = curveU M v - v`。 -/
def gfun (M v : ℝ) : ℝ := curveU M v - v

/-- 编码点附近的方框。 -/
def Box (ε η : ℝ) : Prop :=
  ∀ M v, |M - codeQ| < η → |v| < η → 0 < M ∧ 0 < cr M v ∧ 0 < cd M v ∧ |du M v| < ε

theorem g_hasDerivAt {ε η M v : ℝ} (hb : Box ε η) (hM : |M - codeQ| < η) (hv : |v| < η) :
    HasDerivAt (fun v => gfun M v) (du M v - 1) v := by
  obtain ⟨h0, h1, h2, -⟩ := hb M v hM hv
  exact (hasDerivAt_cu h0 h1.ne' h2.ne').sub (hasDerivAt_id' v)

/-- 中值定理给出的两侧斜率界。 -/
theorem g_slope {ε η M x y : ℝ} (hb : Box ε η) (hM : |M - codeQ| < η) (hx : 0 ≤ x)
    (hxy : x < y) (hy : y < η) :
    (1 - ε) * (y - x) < gfun M x - gfun M y ∧ gfun M x - gfun M y < (1 + ε) * (y - x) := by
  have hin : ∀ t ∈ Set.Icc x y, |t| < η := by
    intro t ht; rw [abs_lt]; constructor <;> linarith [ht.1, ht.2]
  have hcont : ContinuousOn (fun v => gfun M v) (Set.Icc x y) := fun t ht =>
    (g_hasDerivAt hb hM (hin t ht)).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope (fun v => gfun M v) (fun v => du M v - 1)
    hxy hcont (fun t ht => g_hasDerivAt hb hM (hin t (Set.Ioo_subset_Icc_self ht)))
  have hcb := (hb M c hM (hin c (Set.Ioo_subset_Icc_self hc))).2.2.2
  rw [abs_lt] at hcb
  have hyx : 0 < y - x := by linarith
  have key : gfun M x - gfun M y = (1 - du M c) * (y - x) := by
    rw [eq_div_iff hyx.ne'] at hceq
    linarith
  rw [key]
  constructor <;> nlinarith

theorem g_strictAnti {ε η M : ℝ} (hε : ε < 1) (hb : Box ε η) (hM : |M - codeQ| < η) :
    StrictAntiOn (fun v => gfun M v) (Set.Ico 0 η) := by
  intro x hx y hy hxy
  have := (g_slope hb hM hx.1 hxy hy.2).1
  have : 0 < (1 - ε) * (y - x) := mul_pos (by linarith) (by linarith)
  simp only
  linarith

theorem box_exists {ε : ℝ} (hε : 0 < ε) : ∃ η > 0, Box ε η := du_box hε

end Sphere.Work.M550
