import SphereTasks.Part1B
import SphereTasks.Part2
import SphereTasks.Part4

/-!
# M463 的势函数部分

可实现构型的势 `V` 给出内积核 `t ↦ V (2 - 2t)`。由 M201 写成正测度的指数积分加常数，
M202 给出该积分在 `t < 1` 上各阶可导且各阶导数为正，于是得到 `validS4` 的延拓。
构型的内积都小于一，所以能量不变，再由 M126 得到驻点条件。
-/

noncomputable section
open scoped RealInnerProductSpace

namespace Sphere.Work.M463
open Sphere Sphere.Tasks

variable {n : ℕ}

/-- 正谱核的 `validS4` 延拓。 -/
theorem s4_extension (hM201 : M201) (hM202 : M202) {V : ℝ → ℝ} (hv : Admissible V) :
    ∃ g : ℝ → ℝ, validS4 g ∧ ∀ t : ℝ, t < 1 → g t = V (2 - 2 * t) := by
  have hs : Spectrum (fun t => V (2 - 2 * t)) := ⟨V, hv, 0, fun t _ => (add_zero _).symm⟩
  obtain ⟨μ, c, hμ, hf⟩ := (hM201 _).mp hs
  refine ⟨fun t => c + Laplace μ t, ⟨?_, ?_⟩, fun t ht => (hf t ht).symm⟩
  · apply contDiffOn_const.add
    apply contDiffOn_of_differentiableOn_deriv
    intro m _ x hx
    have heq : Set.EqOn (iteratedDerivWithin m (Laplace μ) (Set.Iio 1))
        (iteratedDeriv m (Laplace μ)) (Set.Iio 1) := iteratedDerivWithin_of_isOpen isOpen_Iio
    exact ((hM202 μ hμ m x hx).1.differentiableWithinAt).congr (fun y hy => heq hy) (heq hx)
  · intro x hx
    have hx1 : x < 1 := hx.2
    rw [iteratedDeriv_const_add (by norm_num : 0 < 2),
      iteratedDeriv_const_add (by norm_num : 0 < 3),
      iteratedDeriv_const_add (by norm_num : 0 < 4)]
    exact ⟨(hM202 μ hμ 2 x hx1).2.2, (hM202 μ hμ 3 x hx1).2.2, (hM202 μ hμ 4 x hx1).2.2⟩

theorem inner_lt_one {Y : Points n} (hc : Configuration Y) {i j : Fin n} (hij : i ≠ j) :
    ⟪Y i, Y j⟫ < 1 := by
  have hne : Y i - Y j ≠ 0 := sub_ne_zero.mpr (hc.1.ne hij)
  have hpos : 0 < ‖Y i - Y j‖ ^ 2 := pow_pos (norm_pos_iff.mpr hne) 2
  rw [norm_sub_sq_real, hc.2, hc.2] at hpos
  linarith

theorem energy_kernel {Y : Points n} (hc : Configuration Y) {g V : ℝ → ℝ}
    (hg : ∀ t : ℝ, t < 1 → g t = V (2 - 2 * t)) :
    Energy (dot g) Y = Energy (chord V) Y := by
  unfold Energy
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => ?_
  have hij : i < j := (Finset.mem_filter.mp hj).2
  rw [dot, chord, hg _ (inner_lt_one hc hij.ne), norm_sub_sq_real, hc.2, hc.2]
  congr 1
  ring

/-- 可实现构型是某个 `validS4` 势的驻点。 -/
theorem stationary_of_realizable (hM126 : M126) (hM201 : M201) (hM202 : M202)
    {X : Points n} (hr : Realizable X) : ∃ g : ℝ → ℝ, validS4 g ∧ Stationary g X := by
  obtain ⟨V, hv, hm⟩ := hr
  obtain ⟨g, hg, hgV⟩ := s4_extension hM201 hM202 hv
  have hmin : Minimum (dot g) X := by
    refine ⟨hm.1, fun Y hY => ?_⟩
    rw [energy_kernel hm.1 hgV, energy_kernel hY hgV]
    exact hm.2 Y hY
  have hcd : ContDiffOn ℝ 2 g (Set.Iio 1) := hg.1.of_le (by norm_num)
  exact ⟨g, hg, (hM126 n g X hcd hmin).1⟩

end Sphere.Work.M463
