import SphereTasks.Part8AB
import SphereWork.M815.Closed
import SphereWork.M815.Analytic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# M815: smoothness and evenness of the energy along the design arc
-/

noncomputable section
open scoped RealInnerProductSpace BigOperators Topology
open Real Classical
open Sphere Sphere.Tasks

namespace Sphere.Work.M815

attribute [local fun_prop] ContDiffAt.sin ContDiffAt.cos ContDiffAt.arctan

private lemma designArc_sqrt_nonzero (j : ℕ) (hj : j < 3) :
    1 - ax 0 j ^ 2 - ay 0 j ^ 2 ≠ 0 := by
  have h := proj_lt 0 j
  linarith

lemma designArc_smooth_at_zero : ContDiffAt ℝ 3 designArc 0 := by
  have h0 := designArc_sqrt_nonzero 0 (by norm_num)
  have h1 := designArc_sqrt_nonzero 1 (by norm_num)
  have h2 := designArc_sqrt_nonzero 2 (by norm_num)
  simp only [ax, ay, ang, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_mul, one_mul,
    mul_zero, add_zero, zero_add] at h0 h1 h2
  apply contDiffAt_pi.mpr
  intro i
  apply (contDiffAt_piLp 2).mpr
  intro j
  fin_cases i <;> fin_cases j <;>
    simp [designArc, ax, ay, ah, ang, pairPoint, reflection, mirrorNormal, xyz,
      PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply] <;>
    fun_prop (disch := simp_all)

/-- The orthogonal reflection in the `y` coordinate. -/
def flipY (u : E) : E := xyz (u 0) (-u 1) (u 2)

lemma flipY_inner (p q : E) : ⟪flipY p, flipY q⟫ = ⟪p, q⟫ := by
  simp [flipY, xyz, PiLp.inner_apply, RCLike.inner_apply, Fin.sum_univ_three]

lemma flipY_pair (x y : ℝ) : pairPoint x (-y) = flipY (pairPoint x y) := by
  ext i; fin_cases i <;> simp [flipY, pairPoint, xyz]

lemma flipY_refl (u : E) :
    reflection mirrorNormal (flipY u) = flipY (reflection mirrorNormal u) := by
  ext i; fin_cases i <;>
    simp [reflection, flipY, mirrorNormal, xyz, PiLp.inner_apply, RCLike.inner_apply,
      Fin.sum_univ_three]

lemma trig_neg (v : ℝ) :
    cos (ang (-v) 0) = cos (ang v 0) ∧ sin (ang (-v) 0) = -sin (ang v 0) ∧
    cos (ang (-v) 1) = cos (ang v 2) ∧ sin (ang (-v) 1) = -sin (ang v 2) ∧
    cos (ang (-v) 2) = cos (ang v 1) ∧ sin (ang (-v) 2) = -sin (ang v 1) := by
  have h0 : ang (-v) 0 = 2 * Real.pi - ang v 0 := by
    simp only [ang, Real.arctan_neg]; push_cast; ring
  have h1 : ang (-v) 1 = (2 * Real.pi - ang v 2) + 2 * Real.pi := by
    simp only [ang, Real.arctan_neg]; push_cast; ring
  have h2 : ang (-v) 2 = (2 * Real.pi - ang v 1) + 2 * Real.pi := by
    simp only [ang, Real.arctan_neg]; push_cast; ring
  rw [h0, h1, h2]
  simp only [Real.cos_two_pi_sub, Real.sin_two_pi_sub, Real.cos_add_two_pi, Real.sin_add_two_pi]
  simp

lemma ax_neg (v : ℝ) :
    ax (-v) 0 = ax v 0 ∧ ay (-v) 0 = -ay v 0 ∧
    ax (-v) 1 = ax v 2 ∧ ay (-v) 1 = -ay v 2 ∧
    ax (-v) 2 = ax v 1 ∧ ay (-v) 2 = -ay v 1 := by
  obtain ⟨c0, s0, c1, s1, c2, s2⟩ := trig_neg v
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [ax, ay, c0, s0, c1, s1, c2, s2] <;> ring

lemma ah_neg (v : ℝ) :
    ah (-v) 0 = ah v 0 ∧ ah (-v) 1 = ah v 2 ∧ ah (-v) 2 = ah v 1 := by
  obtain ⟨x0, y0, x1, y1, x2, y2⟩ := ax_neg v
  simp only [ah, x0, y0, x1, y1, x2, y2]
  constructor
  · congr 1; ring
  · constructor <;> congr 1 <;> ring

/-- Pair-exchange permutation corresponding to `v ↦ -v`. -/
def arcRemapPerm : Equiv.Perm (Fin 7) :=
  Equiv.swap (3 : Fin 7) 5 * Equiv.swap (4 : Fin 7) 6

lemma arcRemapPerm_zero : arcRemapPerm 0 = 0 := by decide
lemma arcRemapPerm_one : arcRemapPerm 1 = 1 := by decide
lemma arcRemapPerm_two : arcRemapPerm 2 = 2 := by decide
lemma arcRemapPerm_three : arcRemapPerm 3 = 5 := by decide
lemma arcRemapPerm_four : arcRemapPerm 4 = 6 := by decide
lemma arcRemapPerm_five : arcRemapPerm 5 = 3 := by decide
lemma arcRemapPerm_six : arcRemapPerm 6 = 4 := by decide

lemma arc_symm (v : ℝ) (i : Fin 7) :
    designArc (-v) i = flipY (designArc v (arcRemapPerm i)) := by
  obtain ⟨x0, y0, x1, y1, x2, y2⟩ := ax_neg v
  obtain ⟨h0, h1, h2⟩ := ah_neg v
  fin_cases i
  · change designArc (-v) 0 = flipY (designArc v 0)
    rw [d0, d0]
    ext k; fin_cases k <;> simp [flipY, xyz]
  · change designArc (-v) 1 = flipY (designArc v 1)
    rw [d1, d1]
    simp only [x0, y0, h0]
    ext k; fin_cases k <;> simp [flipY, xyz]
  · change designArc (-v) 2 = flipY (designArc v 2)
    rw [d2, d2]
    simp only [x0, y0, h0]
    ext k; fin_cases k <;> simp [flipY, xyz]
  · change designArc (-v) 3 = flipY (designArc v 5)
    rw [d3, d5]
    simp only [x1, y1, h1]
    ext k; fin_cases k <;> simp [flipY, xyz]
  · change designArc (-v) 4 = flipY (designArc v 6)
    rw [d4, d6]
    simp only [x1, y1, h1]
    ext k; fin_cases k <;> simp [flipY, xyz]
  · change designArc (-v) 5 = flipY (designArc v 3)
    rw [d5, d3]
    simp only [x2, y2, h2]
    ext k; fin_cases k <;> simp [flipY, xyz]
  · change designArc (-v) 6 = flipY (designArc v 4)
    rw [d6, d4]
    simp only [x2, y2, h2]
    ext k; fin_cases k <;> simp [flipY, xyz]

lemma energy_flipY (F : ℝ → ℝ) (X : Points 7) :
    Energy (dot F) (fun i => flipY (X i)) = Energy (dot F) X := by
  unfold Energy dot
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [flipY_inner]

lemma arc_energy_even (F : ℝ → ℝ) (v : ℝ) :
    Energy (dot F) (designArc (-v)) = Energy (dot F) (designArc v) := by
  have h1 : Energy (dot F) (designArc (-v)) =
      Energy (dot F) (fun i => flipY (designArc v (arcRemapPerm i))) := by
    congr 1
    funext i
    exact arc_symm v i
  rw [h1, energy_flipY, energy_perm]

lemma arc_energy_smooth_at_zero (F : ℝ → ℝ) (hF : ContDiff ℝ 3 F) :
    ContDiffAt ℝ 2 (fun v => Energy (dot F) (designArc v)) 0 := by
  have ha : ContDiffAt ℝ 2 designArc 0 := (designArc_smooth_at_zero).of_le (by norm_num)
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

lemma arc_energy_deriv_zero (F : ℝ → ℝ) (hF : ContDiff ℝ 3 F) :
    deriv (fun v => Energy (dot F) (designArc v)) 0 = 0 := by
  let E : ℝ → ℝ := fun v => Energy (dot F) (designArc v)
  have hreg : ContDiffAt ℝ 2 E 0 := arc_energy_smooth_at_zero F hF
  have hdiff : DifferentiableAt ℝ E 0 := hreg.differentiableAt (by norm_num)
  have heven : (fun v => E (-v)) = E := by
    funext v
    exact arc_energy_even F v
  have hcomp : HasDerivAt (fun v => E (-v)) (-deriv E 0) 0 := by
    have h : HasDerivAt E (deriv E 0) (0 : ℝ) := hdiff.hasDerivAt
    have hneg : HasDerivAt (fun v : ℝ => -v) (-1) (0 : ℝ) := by
      have h0 : HasDerivAt (fun v : ℝ => v) (1 : ℝ) (0 : ℝ) := hasDerivAt_id 0
      have hn := h0.neg
      convert hn using 1
    have hc : HasDerivAt (fun v : ℝ => E (-v)) (deriv E 0 * (-1)) (0 : ℝ) := by
      simpa only [Function.comp_def] using h.comp (0 : ℝ) hneg
    have hc' : HasDerivAt (fun v : ℝ => E (-v)) (-deriv E 0) (0 : ℝ) := by
      simpa [mul_comm] using hc
    exact hc' 
  rw [heven] at hcomp
  have h0 := hdiff.hasDerivAt.unique hcomp
  linarith

end Sphere.Work.M815
