import SphereTasks.Part2
import SphereTasks.Part4
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.MeasureTheory.Integral.DominatedConvergence

namespace Sphere.Proofs
open Sphere.Tasks MeasureTheory Filter
open scoped Topology

theorem verifiedM401 (hM201 : M201) (hM202 : M202) : M401 := by
  intro f hf
  obtain ⟨μ, b, hμ, hb⟩ := (hM201 f).mp hf
  let A (j : ℕ) : ℝ := ∫ s, s^j * expPot s (-1) ∂μ
  have hA (j : ℕ) : 0 < A j := by
    obtain ⟨_, he, hp⟩ := hM202 μ hμ j (-1) (by norm_num)
    rwa [he] at hp
  let c (j : ℕ) := A j / (j.factorial : ℝ) + if j = 0 then b else 0
  refine ⟨c, fun j hj => ?_, ?_⟩
  · simpa [c, Nat.ne_of_gt hj] using
      div_pos (hA j) (Nat.cast_pos.mpr (Nat.factorial_pos j))
  intro t ht
  have hpos : ∀ᵐ s ∂μ, 0 ≤ s := by
    have hlt : ∀ᵐ s ∂μ, s ∉ Set.Iic (0 : ℝ) := by
      rw [ae_iff]
      rw [show {a : ℝ | ¬ a ∉ Set.Iic 0} = Set.Iic 0 by ext a; simp only [Set.mem_setOf_eq, not_not]]; exact hμ.2.1
    exact hlt.mono fun s hs => le_of_lt (lt_of_not_ge hs)
  have hx : 0 ≤ 1+t := by linarith [ht.1]
  have hs (k : ℕ) :
      HasSum (fun j : ℕ => (A (j+k) / (j.factorial : ℝ)) * (1+t)^j)
        (∫ s, s^k * expPot s t ∂μ) := by
    let F (j : ℕ) (s : ℝ) := (s^(j+k) * expPot s (-1) / (j.factorial : ℝ)) * (1+t)^j
    have hl (s : ℝ) : HasSum (fun j => F j s) (s^k * expPot s t) := by
      have H := (NormedSpace.expSeries_div_hasSum_exp (s*(1+t))).mul_left (s^k * expPot s (-1))
      rw [← Real.exp_eq_exp_ℝ] at H
      convert H using 1
      · ext j
        simp [F, pow_add, mul_pow]
        ring
      · unfold expPot
        rw [mul_assoc, ← Real.exp_add]
        congr 2 <;> ring
    have hi : Integrable (fun s => s^k * expPot s t) μ := by
      by_contra hnot
      obtain ⟨_, he, hp⟩ := hM202 μ hμ k t ht.2
      rw [he, integral_undef hnot] at hp
      exact (lt_irrefl 0) hp
    have hh := hasSum_integral_of_dominated_convergence F
      (fun j => (by unfold F expPot; fun_prop : Continuous (F j)).aestronglyMeasurable)
      (fun j => hpos.mono fun s hs0 => le_of_eq
        (Real.norm_of_nonneg (by dsimp [F, expPot]; positivity)))
      (ae_of_all μ fun s => (hl s).summable)
      (hi.congr (ae_of_all μ fun s => (hl s).tsum_eq.symm))
      (ae_of_all μ hl)
    convert hh using 1
    ext j
    simp [F, A, integral_mul_const, integral_div]
  constructor
  · have H := (hs 0).add (hasSum_ite_eq 0 b)
    convert H using 1
    · ext j
      by_cases h : j = 0 <;> simp [c, h]
    · rw [hb t ht.2, add_comm]
      simp [Laplace]
  · have hder : deriv f t = ∫ s, s^1 * expPot s t ∂μ := by
      have he : f =ᶠ[𝓝 t] fun x => b + Laplace μ x :=
        Filter.Eventually.mono (Iio_mem_nhds ht.2) fun x hx => hb x hx
      have hd := (hM202 μ hμ 0 t ht.2).1
      simp only [iteratedDeriv_zero] at hd
      rw [he.deriv_eq, deriv_const_add _]
      simpa [iteratedDeriv_succ] using (hM202 μ hμ 1 t ht.2).2.1
    rw [hder]
    convert hs 1 using 1
    ext j
    simp [c, Nat.factorial_succ]
    push_cast
    have hj : (j : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hj] <;> simp
end Sphere.Proofs
