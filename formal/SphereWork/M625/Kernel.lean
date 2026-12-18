/-
Adapted for M625 by @inertia42 from the author's M623 (PR #855).
Source at 1a4d0feaaa517bb167f80cd6bcbb6aa2e7559cd7, formal/SphereWork/M623/Kernel.lean
https://github.com/Phat-137/spherical-configuration-ecology-I/pull/855
CC BY-NC 4.0, see LICENSE and NOTICE.md. This module is relocated to M625.
-/
/-
Adapted for M623 by @inertia42 from the author's M622 (PR #852).
Source at 7a5cc2d39c88a6b812c0f5310a567fbaccf1192c, formal/SphereWork/M622/Kernel.lean
https://github.com/Phat-137/spherical-configuration-ecology-I/pull/852
CC BY-NC 4.0, see LICENSE and NOTICE.md. The namespace and imports have been relocated.
-/
/-
Adapted by @inertia42 from the same author's M624, PR #847, commit
f5edba43636fdfc01f2112b239112d0ee94006fa, formal/SphereWork/M624/.
https://github.com/Phat-137/spherical-configuration-ecology-I/pull/847
CC BY-NC 4.0, see LICENSE and NOTICE.md in the repository root.
This file keeps the derivatives and compact-interval limits from Kernel.lean.
-/
import SphereWork.M625.Coordinates

/-!
# Uniform convergence of the perturbing coefficients at the bipyramid
-/

namespace Sphere.Proofs.M625
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace Topology
noncomputable section

def perturb (L c : ℝ) (k : ℕ) (u : ℝ) : ℝ :=
  balancePent L c * Real.exp (2*u) * 2^k + c * steepPent L u * L^k

theorem tuned_eq (L c u : ℝ) : tunedPent L c 0 u = invOne u + perturb L c 0 u := by
  simp [tunedPent,perturb,add_assoc]

private theorem perturb_deriv (L c t : ℝ) (k : ℕ) :
    HasDerivAt (perturb L c k) (perturb L c (k+1) t) t := by
  have h := ((((hasDerivAt_id' t).const_mul 2).exp.const_mul (balancePent L c)).mul_const
    (2^k)).add (((((hasDerivAt_id' t).sub_const pentCos).const_mul L).exp.div_const
    (L^5)).const_mul c |>.mul_const (L^k))
  convert h using 1
  · rfl
  · unfold perturb steepPent
    rw [pow_succ,pow_succ L k]
    ring

theorem tuned_first (L c : ℝ) {u : ℝ} (hu : u < 1) :
    deriv (tunedPent L c 0) u = deriv invOne u + perturb L c 1 u := by
  rw [show tunedPent L c 0 = fun t => invOne t + perturb L c 0 t from funext (tuned_eq L c),
    deriv_invOne hu.ne]
  exact ((invOne_hasDerivAt hu.ne).add (perturb_deriv L c u 0)).deriv

theorem tuned_second (L c : ℝ) {u : ℝ} (hu : u < 1) :
    iteratedDeriv 2 (tunedPent L c 0) u = iteratedDeriv 2 invOne u + perturb L c 2 u := by
  have he : deriv (tunedPent L c 0) =ᶠ[𝓝 u] fun t => deriv invOne t + perturb L c 1 t := by
    filter_upwards [isOpen_Iio.mem_nhds hu] with t ht using tuned_first L c ht
  have hd : DifferentiableAt ℝ (deriv invOne) u := by
    have hh : deriv invOne =ᶠ[𝓝 u] fun t => 1 / (1-t)^2 := by
      filter_upwards [isOpen_Iio.mem_nhds hu] with t ht using deriv_invOne (ne_of_lt ht)
    have hn : 1-u ≠ 0 := sub_ne_zero.mpr hu.ne'
    exact (show DifferentiableAt ℝ (fun t : ℝ => 1 / (1-t)^2) u by fun_prop (disch := exact pow_ne_zero 2 hn)).congr_of_eventuallyEq hh
  rw [iteratedDeriv_succ (n := 1),iteratedDeriv_one,iteratedDeriv_succ (n := 1),iteratedDeriv_one,he.deriv_eq]
  exact (hd.hasDerivAt.add (perturb_deriv L c u 1)).deriv

theorem perturb_nonneg {L c : ℝ} (hL : 0 < L) (hc : 0 < c)
    (hb : 0 < balancePent L c) (k : ℕ) (u : ℝ) : 0 ≤ perturb L c k u := by
  unfold perturb steepPent
  positivity

theorem perturb_limit (hM : M621) {a b : ℝ} (ha : 0 < a)
    {L c : ℕ → ℝ} (hL : Tendsto L atTop atTop) (hc : ∀ n, c n ∈ Icc a b)
    {u : ℝ} (hu : u ≤ pentCos) {k : ℕ} (hk : k ≤ 3) :
    Tendsto (fun n => perturb (L n) (c n) k u) atTop (𝓝 0) := by
  obtain ⟨L₀,C,_,hC,h⟩ := hM
  have hlarge := hL.eventually (eventually_gt_atTop (max L₀ 1))
  apply squeeze_zero' _ _ (tendsto_const_nhds (x := C*b*Real.exp (2*u)*2^k+b) |>.div_atTop hL)
  · filter_upwards [hlarge] with n hn
    have hL' : 1 < L n := lt_of_le_of_lt (le_max_right _ _) hn
    have hc' := ha.trans_le (hc n).1
    exact perturb_nonneg (zero_lt_one.trans hL') hc'
      ((h _ (lt_of_le_of_lt (le_max_left _ _) hn)).2 _ hc').1 _ _
  · filter_upwards [hlarge] with n hn
    have hL' : 1 < L n := lt_of_le_of_lt (le_max_right _ _) hn
    have hL0 := zero_lt_one.trans hL'
    have hc' := ha.trans_le (hc n).1
    have hb' := (hc n).2
    have hb := hc'.trans_le hb'
    have hbal := ((h _ (lt_of_le_of_lt (le_max_left _ _) hn)).2 _ hc').2.1
    have hbl : balancePent (L n) (c n) ≤ C*b/L n := by
      refine hbal.trans (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hb' hC.le)
        hL0 ?_)
      exact le_self_pow₀ hL'.le (by decide : 4 ≠ 0)
    have hst : steepPent (L n) u * L n ^ k ≤ 1 / L n := by
      have he : Real.exp (L n*(u-pentCos)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hL0.le (sub_nonpos.mpr hu))
      have hp : Real.exp (L n*(u-pentCos)) * L n^k ≤ L n^4 :=
        (mul_le_of_le_one_left (by positivity) he).trans
          (pow_le_pow_right₀ hL'.le (by omega))
      unfold steepPent
      field_simp
      exact hp
    unfold perturb
    calc
      _ ≤ C*b/L n * Real.exp (2*u)*2^k + b*(1/L n) := by
        apply add_le_add
        · gcongr
        · rw [mul_assoc]
          exact mul_le_mul hb' hst (by unfold steepPent; positivity) hb.le
      _ = _ := by ring

end
end Sphere.Proofs.M625
