import SphereTasks.Part8AB
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.InnerProductSpace.Calculus

open scoped BigOperators RealInnerProductSpace Topology
open Sphere Sphere.Tasks
namespace Sphere.Work.M814

/- The local regularity argument is adapted from the independent smoothness lemmas of the repository’s M830 proof (CC BY-NC 4.0). -/
private lemma pairPoint_reflection_of_zero (x y : ℝ)
    (hz : 1-x^2-y^2 = 0) : pairPoint x y = reflection mirrorNormal (pairPoint x y) := by
  ext i
  fin_cases i <;> simp [pairPoint, reflection, mirrorNormal, xyz, PiLp.inner_apply,
    Fin.sum_univ_three, RCLike.inner_apply, hz]

private lemma designArc_sqrt_nonzero (h811 : M811) (j : Fin 3) :
    1 - ((-1 + Real.sqrt 14 * Real.cos (Real.pi + (j.val : ℝ) * (2*Real.pi/3))) / 6)^2 -
      (Real.sqrt 7 * Real.sin (Real.pi + (j.val : ℝ) * (2*Real.pi/3)) / 3)^2 ≠ 0 := by
  have hz : arcRange 0 := by
    change (0:ℝ) ∈ Set.Icc 0 (1 / Real.sqrt 3)
    exact ⟨le_rfl, by positivity⟩
  have hc := (h811.2.1 0 hz).1.1
  intro h
  fin_cases j
  · have hh := pairPoint_reflection_of_zero _ _ h
    have he : designArc 0 1 = designArc 0 2 := by
      simpa [designArc] using hh
    have := hc he
    norm_num at this
  · have hh := pairPoint_reflection_of_zero _ _ h
    have he : designArc 0 3 = designArc 0 4 := by
      simpa [designArc] using hh
    have := hc he
    norm_num at this
  · have hh := pairPoint_reflection_of_zero _ _ h
    have he : designArc 0 5 = designArc 0 6 := by
      simpa [designArc] using hh
    have := hc he
    norm_num at this

attribute [local fun_prop] ContDiffAt.sin ContDiffAt.cos ContDiffAt.arctan

private lemma designArc_smooth_at_zero (h811 : M811) : ContDiffAt ℝ 3 designArc 0 := by
  have h0 := designArc_sqrt_nonzero h811 0
  have h1 := designArc_sqrt_nonzero h811 1
  have h2 := designArc_sqrt_nonzero h811 2
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_ofNat, Nat.cast_zero, zero_mul,
    Nat.cast_one, one_mul, add_zero] at h0 h1 h2
  apply contDiffAt_pi.mpr
  intro i
  apply (contDiffAt_piLp 2).mpr
  intro j
  fin_cases i <;> fin_cases j <;>
    simp [designArc, pairPoint, reflection, mirrorNormal, xyz, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply] <;>
    fun_prop (disch := simp_all)

lemma arc_energy_smooth_at_zero (h811 : M811) (F : ℝ → ℝ) (hF : ContDiff ℝ 3 F) :
    ContDiffAt ℝ 2 (fun v => Energy (dot F) (designArc v)) 0 := by
  have ha : ContDiffAt ℝ 2 designArc 0 := (designArc_smooth_at_zero h811).of_le (by norm_num)
  have hF' : ContDiff ℝ 2 F := hF.of_le (by norm_num)
  have hterm (i j : Fin 7) : ContDiffAt ℝ 2 (fun v => F ⟪designArc v i, designArc v j⟫) 0 := by
    have hi := (contDiffAt_pi.mp ha i).inner ℝ (contDiffAt_pi.mp ha j)
    exact hF'.contDiffAt.comp 0 hi
  unfold Energy dot
  apply ContDiffAt.sum
  intro i hi
  apply ContDiffAt.sum
  intro j hj
  exact hterm i j


end Sphere.Work.M814
