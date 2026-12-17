import SphereTasks.Part1A
import SphereTasks.Part5
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

namespace Sphere.Proofs
open Sphere.Tasks
open Filter
open scoped Topology

namespace M532Work

/-- The additive normalization of the first atom is retained in the spectrum. -/
private lemma twoAtoms (s M H : ℝ) (hs : 0 < s) (hH : 0 < H) :
    FiniteSpectrum (cappedPot (softExp s) M 1 H) 2 := by
  refine ⟨by decide, ![1/s, 1/H * Real.exp (-(H*M))], ![s, H], -(1/s), ?_, ?_⟩
  · intro i
    fin_cases i
    · exact ⟨one_div_pos.mpr hs, hs⟩
    · exact ⟨mul_pos (one_div_pos.mpr hH) (Real.exp_pos _), hH⟩
  · intro t _
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      cappedPot, softExp, expPot]
    rw [show H * (t-M) = -(H*M) + H*t by ring, Real.exp_add]
    ring

end M532Work
open M532Work

theorem verifiedM532 (hM109 : M109) (hM505 : M505) (hM523 : M523) (hM530 : M530) : M532 := by
  have hs : sevenThreshold ≤ 4 := by linarith only [hM523.2.1]
  obtain ⟨δ, hδ⟩ := (hM530 4 1 hs zero_lt_one).exists
  obtain ⟨H, hH, X, hreg, htype, hrank⟩ := ((eventually_gt_atTop (4 : ℝ)).and hδ).exists
  exact hM505 7 2 2 _ X C3v [1,3,3] (Or.inl rfl)
    (twoAtoms 4 (codeM+δ) H (by norm_num) (by linarith only [hH]))
    hreg htype hrank hM109.1

end Sphere.Proofs
