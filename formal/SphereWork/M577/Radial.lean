import SphereTasks.Part5
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FinCases

noncomputable section
namespace Sphere.Proofs.M577Work
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace BigOperators Topology

/-- Parameters are x = √ε and the angle. Working with x gives a smooth
two-sided extension at the limiting cube. -/
abbrev Param := ℝ × ℝ
def cap (x : ℝ) := 1/3 - x^2
def dir (θ : ℝ) : Vec 3 :=
  (Real.cos θ / Real.sqrt 6) • ![-1,-1,2] + (Real.sin θ / Real.sqrt 2) • ![1,-1,0]

lemma dir_zero (θ : ℝ) : ∑ i, dir θ i = 0 := by
  simp [dir,Fin.sum_univ_three]
  ring

lemma dir_unit (θ : ℝ) : ∑ i, (dir θ i)^2 = 1 := by
  have e (a b : ℝ) : (-a + b)^2 + (-a + -b)^2 + (a*2)^2 = 6*a^2 + 2*b^2 := by ring
  simp only [Fin.sum_univ_three]
  simp [dir]
  rw [e]
  norm_num [div_pow,Real.sq_sqrt]
  linarith [Real.sin_sq_add_cos_sq θ]

lemma dir_smooth (i : Fin 3) : ContDiff ℝ 2 (fun θ => dir θ i) := by
  simp only [dir,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  fun_prop

def sumCoord (p : Param) (w : ℝ) (i : Fin 3) :=
  Real.sqrt (4 * cap p.1 ^ 2 + p.1^2 * w * (dir p.2 i)^2)

/-- Rationalize the square root before setting x = 0. -/
def increment (p : Param) (w : ℝ) (i : Fin 3) :=
  w * dir p.2 i ^ 2 / (sumCoord p w i + 2 * cap p.1)

def equation (z : Param × ℝ) : ℝ := 4/3 * ∑ i, increment z.1 z.2 i

lemma sumCoord_zero (θ w : ℝ) (i) : sumCoord (0,θ) w i = 2/3 := by
  unfold sumCoord
  apply (Real.sqrt_eq_iff_eq_sq (by norm_num [cap]) (by norm_num)).mpr
  norm_num [cap]

lemma increment_zero (θ w : ℝ) (i) : increment (0,θ) w i = 3/4 * w * dir θ i ^ 2 := by
  rw [increment,sumCoord_zero]
  simp only [cap]
  ring

lemma equation_zero (θ w : ℝ) : equation ((0,θ),w) = w := by
  simp only [equation,increment_zero,← Finset.mul_sum,dir_unit]
  ring

lemma sumCoord_smooth (i) :
    ContDiffAt ℝ 2 (fun z : Param × ℝ => sumCoord z.1 z.2 i) (0,8) := by
  have d := dir_smooth i
  unfold sumCoord
  apply ContDiffAt.sqrt
  · unfold cap
    fun_prop
  · norm_num [cap]

lemma increment_smooth (i) :
    ContDiffAt ℝ 2 (fun z : Param × ℝ => increment z.1 z.2 i) (0,8) := by
  have d := dir_smooth i
  have c := sumCoord_smooth i
  unfold increment
  apply ContDiffAt.div
  · fun_prop
  · apply c.add
    unfold cap
    fun_prop
  · change sumCoord (0,0) 8 i + 2 * cap 0 ≠ 0
    rw [sumCoord_zero]
    norm_num [cap]

lemma equation_smooth : ContDiffAt ℝ 2 equation (0,8) := by
  exact contDiffAt_const.mul (ContDiffAt.sum fun i _ => increment_smooth i)

structure Branch where
  w : Param → ℝ
  initial : w 0 = 8
  smooth : ContDiffAt ℝ 2 w 0
  graph : ∀ᶠ p in 𝓝 (0 : Param), equation (p,w p) = 8

/-- At x = 0 the normalized constraint is the identity in w,
so the implicit function is smooth across x = 0. -/
lemma branch_exists : Nonempty Branch := by
  have hn : (2 : WithTop ℕ∞) ≠ 0 := by norm_num
  let L := ContinuousLinearMap.inr ℝ Param ℝ
  have inv : ((fderiv ℝ equation (0,8)).comp L).IsInvertible := by
    have hd : HasFDerivAt (equation ∘ L) ((fderiv ℝ equation (0,8)).comp L) 8 :=
      (equation_smooth.differentiableAt hn).hasFDerivAt.comp 8 L.hasFDerivAt
    have e : equation ∘ L = id := funext fun w => equation_zero 0 w
    rw [e] at hd
    exact ⟨ContinuousLinearEquiv.refl ℝ ℝ,(hasFDerivAt_id (𝕜 := ℝ) 8).unique hd⟩
  refine ⟨⟨equation_smooth.implicitFunction hn inv,equation_smooth.implicitFunction_apply_self hn inv,
    equation_smooth.contDiffAt_implicitFunction hn inv,?_⟩⟩
  exact (equation_smooth.eventually_apply_implicitFunction hn inv).mono
    fun p hp => hp.trans (equation_zero 0 8)

end Sphere.Proofs.M577Work
