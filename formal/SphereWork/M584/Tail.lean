/- Entire scalar factor of the exponential tail, adapted from
   SphereProofs/M124.lean by @ChouYuanjue (PR #664),
   2648c8f3f2b7116070f02587daaec7f7a4513b7f, CC BY-NC 4.0. -/
import SphereTasks.Part1B
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ContDiff.Operations

namespace Sphere.Proofs.M584Work
open Sphere.Tasks

open scoped RealInnerProductSpace ContDiff


/-- Removing the first q powers leaves an entire function after factoring
    out the q-th power. The construction also works at zero. -/
lemma remainder (q : ℕ) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ ∀ t : ℝ,
      Real.exp t - ∑ k ∈ Finset.range q, t^k / (k.factorial : ℝ) = t^q * g t := by
  let c := fun k : ℕ => ((k+q).factorial : ℝ)⁻¹
  let p := FormalMultilinearSeries.ofScalars ℝ c
  have hr : p.radius = ⊤ := by
    apply p.radius_eq_top_of_summable_norm
    intro r
    refine Summable.of_nonneg_of_le (fun k => by positivity) ?_
      (NormedSpace.expSeries_div_summable (r : ℝ))
    intro k
    have h : 0 < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    have h' : (k.factorial : ℝ) ≤ ((k+q).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (Nat.le_add_right k q)
    dsimp [p,c]
    rw [FormalMultilinearSeries.ofScalars_norm,Real.norm_eq_abs,abs_of_nonneg (by positivity),
      mul_comm,←div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (by positivity) h h'
  have h := p.hasFPowerSeriesOnBall (by simp [hr])
  have ha := h.analyticOnNhd
  rw [hr,Metric.eball_top] at ha
  refine ⟨p.sum,ha.contDiff,fun t => ?_⟩
  have e := (hasSum_nat_add_iff' q).mpr (NormedSpace.expSeries_div_hasSum_exp t)
  rw [Real.exp_eq_exp_ℝ]
  refine e.unique ?_
  refine ((p.hasSum (x := t) (by rw [hr,Metric.eball_top]; trivial)).mul_left (t^q)).congr_fun
    fun k => ?_
  dsimp [p]
  rw [FormalMultilinearSeries.ofScalars_apply_eq,smul_eq_mul,pow_add]
  unfold c
  ring

lemma tail_two : ∃ g : ℝ → ℝ, ContDiff ℝ 3 g ∧
    ∀ t : ℝ, Real.exp t - (1+t) = t^2 * g t := by
  obtain ⟨g,hg,eg⟩ := remainder 2
  refine ⟨g,hg.of_le (by simp),fun t => ?_⟩
  simpa [Finset.sum_range_succ] using eg t

end Sphere.Proofs.M584Work
