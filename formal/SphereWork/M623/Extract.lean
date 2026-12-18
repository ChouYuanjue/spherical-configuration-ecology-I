/-
Adapted for M623 by @inertia42 from the author's M622 (PR #852).
Source at 7a5cc2d39c88a6b812c0f5310a567fbaccf1192c, formal/SphereWork/M622/Extract.lean
https://github.com/Phat-137/spherical-configuration-ecology-I/pull/852
CC BY-NC 4.0, see LICENSE and NOTICE.md. The angular differentiation formula now covers every order at least ten.
-/
import SphereWork.M623.Partial
import SphereWork.M623.Stable

/-!
# Reading the phase derivative off two rays

Vary the coefficient of the second invariant continuously from −1 to 1.
Its derivative contributes exactly the factor r¹⁰. The resulting shift in radial order
applies to the tenth, twelfth and twentieth derivatives.
-/

namespace Sphere.Proofs.M623
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section

def probe (P : Plane → ℝ) (h : ℝ) (p : ℝ × ℝ) :=
  P ((h*p.2)^2, p.1*(h*p.2)^10)

private theorem shift_order (n : ℕ) {g : ℝ → ℝ} (hg : ContDiffAt ℝ (n+10:ℕ) g 0) :
    iteratedDeriv (n+10) (fun r => r^10 * g r) 0 =
      ((n+10).factorial:ℝ) / n.factorial * iteratedDeriv n g 0 := by
  rw [iteratedDeriv_fun_mul (f := fun r : ℝ => r^10) (by fun_prop) hg]
  rw [Finset.sum_eq_single 10]
  · rw [iteratedDeriv_fun_pow_zero,ite_eq_left rfl,Nat.add_sub_cancel]
    congr 1
    rw [eq_div_iff (by positivity : (n.factorial:ℝ) ≠ 0),mul_right_comm]
    exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial n 10
  · intro i _ hi
    rw [iteratedDeriv_fun_pow_zero]
    simp [hi]
  · intro h
    simp at h

theorem probe_slope {P : Plane → ℝ} (hp : ContDiffAt ℝ ∞ P 0) (h a : ℝ) (n : ℕ) :
    HasDerivAt (radial (n+10) (probe P h))
      (((n+10).factorial:ℝ) / n.factorial * (h^10 *
        radial n (probe (dd (0,1) P) h) a)) a := by
  let p (t : ℝ × ℝ) : Plane := ((h*t.2)^2,t.1*(h*t.2)^10)
  have p0 : p (a,0) = 0 := by simp [p]
  have hs : ContDiffAt ℝ ∞ P (p (a,0)) := by rw [p0]; exact hp
  have hprobe : ContDiffAt ℝ ∞ (probe P h) (a,0) :=
    hs.comp (a,0) (show ContDiffAt ℝ ∞ p (a,0) by unfold p; fun_prop)
  have ht := radial_deriv (n+10) hprobe
  let g (r : ℝ) := h^10 * dd (0,1) P (p (a,r))
  have hg : ContDiffAt ℝ (n+10:ℕ) g 0 := by
    have hd : ContDiffAt ℝ (n+10:ℕ) (dd (0,1) P) (p (a,0)) := dd_smooth _ hs (by simp)
    have hg₁ := hd.comp 0 (show ContDiffAt ℝ (n+10:ℕ) (fun r => p (a,r)) 0 by unfold p; fun_prop)
    exact contDiffAt_const.mul hg₁
  have he : (fun r => deriv (fun b => probe P h (b,r)) a) =ᶠ[𝓝 0]
      (fun r => r^10 * g r) := by
    have hu : ContDiffAt ℝ 1 P (p (a,0)) := hs.of_le (by simp)
    have hv : Continuous (fun r => p (a,r)) := by unfold p; fun_prop
    filter_upwards [(hv.tendsto 0).eventually (hu.eventually (by simp))] with r hr
    have hd : HasDerivAt (fun b => p (b,r)) ((h*r)^10 • ((0,1):Plane)) a := by
      simpa [p] using (hasDerivAt_const a ((h*r)^2)).prodMk
        ((hasDerivAt_id' a).mul_const ((h*r)^10))
    have hder := (hr.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt a
      (f := fun b => p (b,r)) hd
    change deriv (P ∘ fun b => p (b,r)) a = _
    rw [hder.deriv,map_smul,smul_eq_mul,mul_pow]
    unfold g dd
    ring
  rw [he.iteratedDeriv_eq (n+10),shift_order n hg] at ht
  unfold g at ht
  rw [iteratedDeriv_const_mul_field] at ht
  exact ht

theorem probe_tenth {P : Plane → ℝ} (hp : ContDiffAt ℝ ∞ P 0) (h a : ℝ) :
    HasDerivAt (radial 10 (probe P h))
      ((10:ℕ).factorial * (h^10 * phaseDer P 1)) a := by
  have h' : HasDerivAt (fun t : ℝ => ((0:ℝ),t)) (0,1) 0 :=
    (hasDerivAt_const 0 (0:ℝ)).prodMk (hasDerivAt_id' _)
  have he : phaseDer P 1 = dd (0,1) P 0 := by
    rw [phaseDer,iteratedDeriv_one]
    exact (dd_curve (0,1) (g := fun t : ℝ => ((0:ℝ),t)) (hp.differentiableAt (by simp)) h').deriv
  rw [he]
  have h₀ : radial 0 (probe (dd (0,1) P) h) a = dd (0,1) P 0 := by
    simp [radial,probe]
    rfl
  simpa only [zero_add,h₀,Nat.factorial_zero,Nat.cast_one,div_one] using probe_slope hp h a 0

theorem phase_extraction {P : Plane → ℝ} (hp : AnalyticAt ℝ P 0) (h : ℝ) :
    radial 10 (probe P h) 1 - radial 10 (probe P h) (-1) =
      2 * (10:ℕ).factorial * h^10 * phaseDer P 1 := by
  let K := (10:ℕ).factorial * (h^10 * phaseDer P 1)
  let f := fun a => radial 10 (probe P h) a - a*K
  have hf (a : ℝ) : HasDerivAt f 0 a := by
    have hd := (probe_tenth hp.contDiffAt h a).sub ((hasDerivAt_id' a).mul_const K)
    simp only [one_mul,K,sub_self] at hd
    exact hd
  have he := is_const_of_deriv_eq_zero (fun a => (hf a).differentiableAt)
    (fun a => (hf a).deriv) 1 (-1)
  unfold f K at he
  linarith

end
end Sphere.Proofs.M623
