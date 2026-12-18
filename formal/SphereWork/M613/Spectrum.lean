import SphereTasks.Part6
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/- The resolvent spectrum proof adapts accepted M607, Runcheng Zhang
   (upstream commit 0dc7936), CC BY-NC 4.0. -/

noncomputable section
namespace Sphere.Proofs.M613Work
open Sphere.Tasks
open scoped Topology

private def potential (d : ℝ) := 2 * d⁻¹
private def term (k : ℕ) (d : ℝ) :=
  ((-1:ℝ)^k * (k.factorial:ℝ) * 2) * d^(-(k:ℤ)-1)
private theorem power (k : ℕ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (term k) (term (k+1) x) x := by
  have h := (hasDerivAt_zpow (-(k:ℤ)-1) x (Or.inl hx.ne')).const_mul
    ((-1:ℝ)^k * (k.factorial:ℝ) * 2)
  change HasDerivAt (term k) _ x at h
  rw [show -(k:ℤ)-1-1 = -((k+1:ℕ):ℤ)-1 by omega] at h
  convert h using 1
  unfold term
  rw [pow_succ,Nat.factorial_succ]
  push_cast
  ring

private theorem it (k : ℕ) (d : ℝ) (hd : 0 < d) :
    iteratedDeriv k potential d = term k d := by
  induction k generalizing d with
  | zero => simp [potential,term]
  | succ k ih =>
    have he : iteratedDeriv k potential =ᶠ[𝓝 d] term k :=
      (lt_mem_nhds hd).mono fun x hx => ih x hx
    rw [iteratedDeriv_succ,he.deriv_eq,(power k hd).deriv]

theorem invOneSpectrum : Spectrum invOne := by
  refine ⟨potential,⟨⟨1,2,by norm_num,by norm_num,by norm_num [potential]⟩,?_⟩,0,?_⟩
  · intro k d hd
    have he : iteratedDeriv k potential =ᶠ[𝓝 d] term k :=
      (lt_mem_nhds hd).mono fun x hx => it k x hx
    refine ⟨((power k hd).congr_of_eventuallyEq he).differentiableAt,?_⟩
    rw [it k d hd,term,← mul_assoc,← mul_assoc,← mul_assoc,← pow_two]
    positivity
  · intro t ht
    unfold invOne potential
    rw [show 2-2*t = 2*(1-t) by ring,mul_inv_rev]
    ring

end Sphere.Proofs.M613Work
