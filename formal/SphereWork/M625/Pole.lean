/-
Adapted for M625 by @inertia42 from the author's M618 (PR #834).
Source at 7332da86fa5c0746ad774e0751fe37cf3533492d, formal/SphereWork/M618/Ray.lean
https://github.com/Phat-137/spherical-configuration-ecology-I/pull/834
CC BY-NC 4.0, see LICENSE and NOTICE.md. Apply the pole reflection to obtain the full first derivative.
-/
import SphereWork.M625.First
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Inv

noncomputable section
namespace Sphere.Proofs.M625
open Sphere.Tasks Filter Real
open scoped RealInnerProductSpace Topology

variable {f : ℝ → ℝ} {W : ℝ × ℝ → Points 7} {P : ℝ × ℝ → ℝ}

/-- The two Fourier frequencies are distinct. A linear intertwiner from
the second harmonic to the horizontal plane of a pole must vanish. -/
lemma north_zero (h : reducedPent f W P) (z : ℝ × ℝ) :
    jet W 1 z 0 = 0 := by
  let T := phaseTurn (2*step)
  have he (u) : jet W 1 (T u) 0 = spinIso (jet W 1 u 0) := by
    rw [show T = phaseTurn (2*step) from rfl,WSpinJet h]
    rfl
  have eq : T (T z) + z = (2*cos (2*step)) • T z := by
    apply Prod.ext <;> simp [T,phaseTurn]
    · linear_combination -z.1 * sin_sq_add_cos_sq (2*step)
    · linear_combination -z.2 * sin_sq_add_cos_sq (2*step)
  have aux : spinIso (spinIso (jet W 1 z 0)) + jet W 1 z 0 =
      (2*cos (2*step)) • spinIso (jet W 1 z 0) := by
    rw [← he,← he,jetOneLinear,jetOneLinear,jetOneLinear,
      ← Pi.add_apply,← map_add,eq,map_smul,Pi.smul_apply]
  let x := jet W 1 z 0
  have c : cos (2*step) < cos step :=
    cos_lt_cos_of_nonneg_of_le_pi (by unfold step; positivity)
      (by unfold step; linarith [Real.pi_pos]) (by unfold step; linarith [Real.pi_pos])
  have d : cos (2*step) < 1 := c.trans_le (cos_le_one _)
  have plane (k : Fin 3) (hk : k ≠ 2) :
      spinIso (spinIso x) k + x k = 2*cos step * spinIso x k := by
    fin_cases k <;> try exact (hk rfl).elim
    · simp [turn,xyz]; linear_combination -x 0 * sin_sq_add_cos_sq step
    · simp [turn,xyz]; linear_combination -x 1 * sin_sq_add_cos_sq step
  have hv : spinIso x = 0 := by
    apply PiLp.ext
    intro k
    have e : spinIso (spinIso x) k + x k = 2*cos (2*step)*spinIso x k :=
      congrArg (fun v : E => v k) aux
    change spinIso x k = 0
    by_cases hk : k = 2
    · subst k
      have e' : 2 * spinIso x 2 = 2*cos (2*step)*spinIso x 2 := by
        have ez (u : E) : spinIso u 2 = u 2 := by simp [turn,xyz]
        rw [ez,ez] at e
        rw [ez, two_mul (x 2)]
        exact e
      exact (mul_eq_zero.mp (show (2-2*cos (2*step))*spinIso x 2 = 0 by
        linear_combination e')).resolve_left (by linarith)
    · rw [plane k hk] at e
      exact (mul_eq_zero.mp (show (2*cos step-2*cos (2*step))*spinIso x k = 0 by
        linear_combination e)).resolve_left (by linarith)
  exact spinIso.injective (hv.trans (map_zero spinIso).symm)

theorem jet_zero (h : reducedPent f W P) (z : ℝ × ℝ) :
    jet W 1 z = 0 := by
  funext i
  by_cases hn : i = 0
  · subst i; exact north_zero h z
  by_cases hs : i = 1
  · subst i
    have he := congrFun (WReflectJet h 1 z) 0
    rw [north_zero h] at he
    change 0 = reflectIso (jet W 1 z 1) at he
    exact reflectIso.injective (he.symm.trans (map_zero reflectIso).symm)
  have he : i = pentRingIndex (i.val-2) := by
    have h1 : i.val ≠ 1 := fun he => hs (Fin.ext he)
    have h2 : i.val ≠ 0 := fun he => hn (Fin.ext he)
    apply Fin.ext
    change i.val = 2 + (i.val-2)%5
    omega
  rw [he]
  exact PiLp.ext fun k => equatorFirstZero h z _ k

end Sphere.Proofs.M625
