import SphereTasks.Part2
import Mathlib.Analysis.Convex.Deriv

/-!
# M816：正谱势的导数

由 M201 把正谱势写成 `c + Laplace μ`，再由 M202 得各阶导数在 `t < 1` 上存在且为正
（写法改编自已合并的 M801 证明）。于是 `f` 在 `t < 1` 处的导数 `g` 严格递增且是凸函数。
-/

noncomputable section

namespace Sphere.Work.M816
open Sphere Sphere.Tasks
open scoped Topology

theorem spec_deriv (hM201 : M201) (hM202 : M202) {f : ℝ → ℝ} (hf : Spectrum f) :
    ∃ g : ℝ → ℝ, (∀ x, x < 1 → HasDerivAt f (g x) x) ∧ StrictMonoOn g (Set.Iio 1) ∧
      ConvexOn ℝ (Set.Iio 1) g := by
  obtain ⟨μ, c₀, hμ, hf_eq⟩ := (hM201 f).mp hf
  let g₁ : ℝ → ℝ := iteratedDeriv 1 (Laplace μ)
  let g₂ : ℝ → ℝ := iteratedDeriv 2 (Laplace μ)
  let g₃ : ℝ → ℝ := iteratedDeriv 3 (Laplace μ)
  have hd0 (u : ℝ) (hu : u < 1) : HasDerivAt (Laplace μ) (g₁ u) u := by
    simpa [g₁, iteratedDeriv_zero, iteratedDeriv_one] using (hM202 μ hμ 0 u hu).1.hasDerivAt
  have hd1 (u : ℝ) (hu : u < 1) : HasDerivAt g₁ (g₂ u) u := by
    have h := (hM202 μ hμ 1 u hu).1.hasDerivAt
    simpa [g₁, g₂, iteratedDeriv_succ] using h
  have hd2 (u : ℝ) (hu : u < 1) : HasDerivAt g₂ (g₃ u) u := by
    have h := (hM202 μ hμ 2 u hu).1.hasDerivAt
    simpa [g₂, g₃, iteratedDeriv_succ] using h
  have hg2 (u : ℝ) (hu : u < 1) : 0 < g₂ u := (hM202 μ hμ 2 u hu).2.2
  have hg3 (u : ℝ) (hu : u < 1) : 0 < g₃ u := (hM202 μ hμ 3 u hu).2.2
  have hint : interior (Set.Iio (1 : ℝ)) = Set.Iio 1 := interior_Iio
  have hc1 : ContinuousOn g₁ (Set.Iio 1) := fun u hu =>
    (hd1 u hu).continuousAt.continuousWithinAt
  have hc2 : ContinuousOn g₂ (Set.Iio 1) := fun u hu =>
    (hd2 u hu).continuousAt.continuousWithinAt
  have hmono2 : StrictMonoOn g₂ (Set.Iio 1) :=
    strictMonoOn_of_deriv_pos (convex_Iio 1) hc2 (fun u hu => by
      rw [hint] at hu
      rw [(hd2 u hu).deriv]
      exact hg3 u hu)
  refine ⟨g₁, ?_, ?_, ?_⟩
  · intro x hx
    have hev : f =ᶠ[𝓝 x] fun t => c₀ + Laplace μ t := by
      filter_upwards [isOpen_Iio.mem_nhds hx] with t ht
      exact hf_eq t ht
    exact ((hd0 x hx).const_add c₀).congr_of_eventuallyEq hev
  · exact strictMonoOn_of_deriv_pos (convex_Iio 1) hc1 (fun u hu => by
      rw [hint] at hu
      rw [(hd1 u hu).deriv]
      exact hg2 u hu)
  · refine MonotoneOn.convexOn_of_deriv (convex_Iio 1) hc1 ?_ ?_
    · rw [hint]
      exact fun u hu => (hd1 u hu).differentiableAt.differentiableWithinAt
    · rw [hint]
      intro x hx y hy hxy
      rw [(hd1 x hx).deriv, (hd1 y hy).deriv]
      exact hmono2.monotoneOn hx hy hxy

/-- 凸函数在三点上的割线不等式。 -/
theorem conv3 {g : ℝ → ℝ} (hg : ConvexOn ℝ (Set.Iio 1) g) {v1 v2 v3 : ℝ} (h12 : v1 < v2)
    (h23 : v2 < v3) (h3 : v3 < 1) :
    (v3 - v1) * g v2 ≤ (v3 - v2) * g v1 + (v2 - v1) * g v3 := by
  have h13 : 0 < v3 - v1 := by linarith
  have ha : 0 ≤ (v3 - v2) / (v3 - v1) := div_nonneg (by linarith) h13.le
  have hb : 0 ≤ (v2 - v1) / (v3 - v1) := div_nonneg (by linarith) h13.le
  have hab : (v3 - v2) / (v3 - v1) + (v2 - v1) / (v3 - v1) = 1 := by
    field_simp; ring
  have key := hg.2 (show v1 ∈ Set.Iio (1 : ℝ) from by simp only [Set.mem_Iio]; linarith)
    (show v3 ∈ Set.Iio (1 : ℝ) from h3) ha hb hab
  have hpt : ((v3 - v2) / (v3 - v1)) • v1 + ((v2 - v1) / (v3 - v1)) • v3 = v2 := by
    simp only [smul_eq_mul]; field_simp; ring
  rw [hpt] at key
  simp only [smul_eq_mul] at key
  have := mul_le_mul_of_nonneg_left key h13.le
  calc (v3 - v1) * g v2 ≤ (v3 - v1) * ((v3 - v2) / (v3 - v1) * g v1 +
        (v2 - v1) / (v3 - v1) * g v3) := this
    _ = (v3 - v2) * g v1 + (v2 - v1) * g v3 := by field_simp

end Sphere.Work.M816
