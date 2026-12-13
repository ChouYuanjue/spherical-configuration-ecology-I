import SphereTasks.Part1TamBase
import SphereTasks.Part1TamCases

namespace Sphere.Proofs
open Sphere.Tasks Sphere.Tasks.Coding
open scoped RealInnerProductSpace

namespace M192Work

private lemma codeQ_facts :
    0 < codeQ ∧ codeQ < 1 ∧ 7 * codeQ ^ 2 + 2 * codeQ = 1 := by
  have hs : 0 < Real.sqrt 2 := by positivity
  unfold codeQ
  have hd : 0 < 1 + 2 * Real.sqrt 2 := by positivity
  refine ⟨one_div_pos.mpr hd, (div_lt_iff₀ hd).mpr (by linarith), ?_⟩
  field_simp
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

-- The two common neighbours of the middle pair determine the next point.
private lemma recurrence (hM153 : M153) (Y : Points 8) (hY : Configuration Y)
    (p : Equiv.Perm (Fin 8))
    (hc : ∀ i, ⟪Y (p i), Y (p (i+1))⟫ = codeQ ∧ ⟪Y (p i), Y (p (i+2))⟫ = codeQ)
    (i : Fin 8) :
    Y (p i) + Y (p (i+3)) =
      (2 * codeQ / (1 + codeQ)) • (Y (p (i+1)) + Y (p (i+2))) ∧
    ⟪Y (p i), Y (p (i+3))⟫ = -3 * codeQ := by
  obtain ⟨hq, hq1, heq⟩ := codeQ_facts
  have hidx : ∀ a : Fin 8, a+1 ≠ a+2 ∧ a ≠ a+3 ∧ a+1 ≠ a ∧ a+2 ≠ a ∧
      a+1 ≠ a+3 ∧ a+2 ≠ a+3 := by decide
  obtain ⟨h12, h03, h10, h20, h13, h23⟩ := hidx i
  have hmid : ⟪Y (p (i+1)), Y (p (i+2))⟫ = codeQ := by
    simpa only [add_assoc, show (1 : Fin 8) + 1 = 2 by rfl] using (hc (i+1)).1
  have h := (hM153 Y codeQ hY hq hq1 _ _ (p.injective.ne h12)).2
    _ _ (p.injective.ne h03)
    ⟨p.injective.ne h10, by rw [real_inner_comm]; exact (hc i).1⟩
    ⟨p.injective.ne h20, by rw [real_inner_comm]; exact (hc i).2⟩
    ⟨p.injective.ne h13, by
      simpa only [add_assoc, show (1 : Fin 8) + 2 = 3 by rfl] using (hc (i+1)).2⟩
    ⟨p.injective.ne h23, by
      simpa only [add_assoc, show (2 : Fin 8) + 1 = 3 by rfl] using (hc (i+2)).1⟩
  rw [hmid] at h
  refine ⟨h.1, ?_⟩
  apply mul_left_cancel₀ (show 1 + codeQ ≠ 0 by linarith)
  linarith only [h.2, heq]

end M192Work

open M192Work

theorem verifiedM192 (hM153 : M153) : M192 := by
  intro Y hY hcycle
  obtain ⟨p, hc⟩ := hcycle
  have hrec := recurrence hM153 Y hY p hc
  have hfour (i : Fin 8) : ⟪Y (p i), Y (p (i+4))⟫ = 2 * codeQ - 1 := by
    have h := congrArg (fun v : E => ⟪Y (p i), v⟫) (hrec (i+1)).1
    simp only [add_assoc, show (1 : Fin 8) + 1 = 2 by rfl,
      show (1 : Fin 8) + 2 = 3 by rfl, show (1 : Fin 8) + 3 = 4 by rfl,
      inner_add_right, inner_smul_right, (hc i).1, (hc i).2, (hrec i).2] at h
    obtain ⟨hq, _, heq⟩ := codeQ_facts
    have hd : 0 < 1 + codeQ := by linarith
    have hval : 2 * codeQ / (1 + codeQ) * (codeQ + -3 * codeQ) = 3 * codeQ - 1 := by
      field_simp
      linarith only [heq]
    linarith only [h, hval]
  -- Exhaust the eight displacements, keeping the initial index arbitrary.
  have table (i d : Fin 8) : ⟪Y (p i), Y (p (i+d))⟫ = eightStepValue d := by
    fin_cases d
    · change ⟪Y (p i), Y (p (i+0))⟫ = 1
      rw [add_zero, real_inner_self_eq_norm_sq, hY.2, one_pow]
    · exact (hc i).1
    · exact (hc i).2
    · exact (hrec i).2
    · exact hfour i
    · change ⟪Y (p i), Y (p (i+5))⟫ = -3 * codeQ
      rw [real_inner_comm]
      simpa only [add_assoc, show (5 : Fin 8) + 3 = 0 by rfl, add_zero]
        using (hrec (i+5)).2
    · change ⟪Y (p i), Y (p (i+6))⟫ = codeQ
      rw [real_inner_comm]
      simpa only [add_assoc, show (6 : Fin 8) + 2 = 0 by rfl, add_zero]
        using (hc (i+6)).2
    · change ⟪Y (p i), Y (p (i+7))⟫ = codeQ
      rw [real_inner_comm]
      simpa only [add_assoc, show (7 : Fin 8) + 1 = 0 by rfl, add_zero]
        using (hc (i+7)).1
  refine ⟨p.symm, fun i j => ?_⟩
  simpa only [add_sub_cancel, Equiv.apply_symm_apply] using
    table (p.symm i) (p.symm j - p.symm i)

end Sphere.Proofs
