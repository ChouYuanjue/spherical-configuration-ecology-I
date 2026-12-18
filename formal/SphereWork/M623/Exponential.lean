/-
Adapted for M623 by @inertia42 from the author's M622 (PR #852).
Source at 7a5cc2d39c88a6b812c0f5310a567fbaccf1192c, formal/SphereWork/M622/Exponential.lean
https://github.com/Phat-137/spherical-configuration-ecology-I/pull/852
CC BY-NC 4.0, see LICENSE and NOTICE.md. The recurrence is evaluated through order twenty.
-/
import SphereWork.M623.Partial
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # The twentieth derivative of an exponential of a quadratic -/

namespace Sphere.Proofs.M623
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section

private theorem deriv_mul_id (n : ℕ) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    iteratedDeriv (n+1) (fun t => t*f t) 0 = (n+1 : ℝ) * iteratedDeriv n f 0 := by
  have hh : ContDiffAt ℝ (n+1 : ℕ) f 0 := hf.contDiffAt.of_le (by simp)
  rw [iteratedDeriv_fun_mul (f := fun r : ℝ => r) (by fun_prop) hh,Finset.sum_eq_single 1]
  · rw [iteratedDeriv_fun_id_zero]
    simp
  · intro i _ hi
    rw [iteratedDeriv_fun_id_zero]
    simp [hi]
  · intro h
    simp at h

private theorem exp_step (A : ℝ) (n : ℕ) :
    iteratedDeriv (n+2) (fun t => Real.exp (A*t^2)) 0 =
      2*A*((n+1 : ℝ) * iteratedDeriv n (fun t => Real.exp (A*t^2)) 0) := by
  let f (t : ℝ) := Real.exp (A*t^2)
  have hf : ContDiff ℝ ∞ f := by unfold f; fun_prop
  have hd : deriv f = fun t => 2*A*(t*f t) := by
    funext t
    have h : HasDerivAt f (Real.exp (A*t^2) * (A * ((2:ℕ) * t ^ (2-1) * 1))) t :=
      (((hasDerivAt_id' t).pow 2).const_mul A).exp
    rw [h.deriv]
    unfold f
    norm_num
    ring
  change iteratedDeriv (n+2) f 0 = _
  rw [iteratedDeriv_succ' (n := n+1),hd,iteratedDeriv_const_mul_field,deriv_mul_id n hf]

theorem exp_twentieth (A : ℝ) :
    iteratedDeriv 20 (fun t => Real.exp (A*t^2)) 0 = ((20:ℕ).factorial:ℝ)/3628800 * A^10 := by
  rw [exp_step A 18,exp_step A 16,exp_step A 14,exp_step A 12,exp_step A 10,
    exp_step A 8,exp_step A 6,exp_step A 4,exp_step A 2,exp_step A 0]
  norm_num [Nat.factorial]
  ring

theorem exp_sum_twentieth (A : Fin 5 → ℝ) (B : ℝ) :
    iteratedDeriv 20 (fun t => (∑ i, Real.exp (A i*t^2)) + B*t^2) 0 =
      ((20:ℕ).factorial:ℝ)/3628800 * ∑ i, (A i)^10 := by
  have hc (i : Fin 5) : ContDiffAt ℝ 20 (fun t : ℝ => Real.exp (A i*t^2)) 0 :=
    by fun_prop
  have hb : ContDiffAt ℝ 20 (fun t : ℝ => B*t^2) 0 := by fun_prop
  have hs : ContDiffAt ℝ 20 (fun t : ℝ => ∑ i, Real.exp (A i*t^2)) 0 :=
    ContDiffAt.sum fun i _ => hc i
  rw [iteratedDeriv_fun_add hs hb,iteratedDeriv_const_mul_field,
    iteratedDeriv_fun_pow_zero,iteratedDeriv_fun_sum (fun i _ => hc i)]
  simp only [exp_twentieth,Finset.mul_sum]
  norm_num

end
end Sphere.Proofs.M623
