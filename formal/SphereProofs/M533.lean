import SphereTasks.Part1A
import SphereTasks.Part5
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

namespace Sphere.Proofs
open Sphere.Tasks
open Filter
open scoped Topology

namespace M533Work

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

end M533Work
open M533Work

theorem verifiedM533 (hM107 : M107) (hM505 : M505) (hM523 : M523) (hM531 : M531) : M533 := by
  have hs : 1 < sevenThreshold := by linarith only [hM523.1]
  obtain ⟨δ, hδ⟩ := (hM531 1 1 zero_lt_one hs zero_lt_one).exists
  obtain ⟨H, hH, X, hreg, htype, hrank⟩ := ((eventually_gt_atTop (1 : ℝ)).and hδ).exists
  exact hM505 7 2 6 _ X Cs [1,1,1,2,2] (Or.inl rfl)
    (twoAtoms 1 (codeM+δ) H (by norm_num) (by linarith only [hH]))
    hreg htype hrank hM107.1

end Sphere.Proofs
