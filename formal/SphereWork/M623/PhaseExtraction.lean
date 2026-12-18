import SphereWork.M623.Extract

/-!
# Extracting the second phase derivative

Differentiation twice in the phase multiplier removes all twenty powers of
the radius. The centered second difference is exact for this quadratic.
-/

namespace Sphere.Proofs.M623
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section


theorem vertical_deriv {P : Plane → ℝ} {s v : ℝ} (hp : DifferentiableAt ℝ P (s,v)) :
    deriv (fun t => P (s,t)) v = dd (0,1) P (s,v) := by
  have hu : HasDerivAt (fun t : ℝ => (s,t)) (0,1) v :=
    (hasDerivAt_const v s).prodMk (hasDerivAt_id' _)
  exact (dd_curve (0,1) (g := fun t : ℝ => (s,t)) hp hu).deriv

theorem phase2_eq {P : Plane → ℝ} (hp : AnalyticAt ℝ P 0) :
    phaseDer P 2 = phaseDer (dd (0,1) P) 1 := by
  have hd : ContDiffAt ℝ 1 P 0 := hp.contDiffAt
  have ht : Tendsto (fun t : ℝ => ((0:ℝ),t)) (𝓝 0) (𝓝 0) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have he : deriv (fun t => P (0,t)) =ᶠ[𝓝 0] fun t => dd (0,1) P (0,t) := by
    filter_upwards [ht.eventually (hd.eventually (by simp))] with v hv
    exact vertical_deriv (hv.differentiableAt one_ne_zero)
  unfold phaseDer
  rw [iteratedDeriv_succ' (n := 1)]
  exact he.iteratedDeriv_eq 1

private theorem centered_difference {f g : ℝ → ℝ} {K : ℝ}
    (hf : ∀ a, HasDerivAt f (g a) a) (hg : ∀ a, HasDerivAt g K a) :
    f 1 + f (-1) - 2*f 0 = K := by
  have he (a : ℝ) : HasDerivAt (fun t => g t - t*K) 0 a := by
    have h := (hg a).sub ((hasDerivAt_id' a).mul_const K)
    rw [one_mul,sub_self] at h
    exact h
  have hlin (a : ℝ) : g a = g 0 + a*K := by
    have h := is_const_of_deriv_eq_zero (fun a => (he a).differentiableAt)
      (fun a => (he a).deriv) a 0
    simp only [zero_mul,sub_zero] at h
    linarith
  let q := fun t : ℝ => f t - (t*g 0 + t^2*(K/2))
  have hq (a : ℝ) : HasDerivAt q 0 a := by
    have h := (hf a).sub (((hasDerivAt_id' a).mul_const (g 0)).add
      (((hasDerivAt_id' a).pow 2).mul_const (K/2)))
    rw [hlin a] at h
    convert h using 1
    norm_num
    ring
  have hsame (a : ℝ) := is_const_of_deriv_eq_zero (fun a => (hq a).differentiableAt)
    (fun a => (hq a).deriv) a 0
  unfold q at hsame
  linarith [hsame 1,hsame (-1)]

theorem phase2_extraction {P : Plane → ℝ} (hp : AnalyticAt ℝ P 0) (h : ℝ) :
    radial 20 (probe P h) 1 + radial 20 (probe P h) (-1) -
      2*radial 20 (probe P h) 0 = (20:ℕ).factorial * h^20 * phaseDer P 2 := by
  let J := dd (0,1) P
  let A := ((20:ℕ).factorial:ℝ)/(10:ℕ).factorial
  let g := fun a => A*(h^10*radial 10 (probe J h) a)
  apply centered_difference (g := g)
  · exact fun a => probe_slope hp.contDiffAt h a 10
  · intro a
    have hJ : ContDiffAt ℝ ∞ J 0 :=
      dd_smooth _ (hp.contDiffAt (n := ∞)) (by simp)
    have hd := ((probe_tenth hJ h a).const_mul (h^10)).const_mul A
    rw [phase2_eq hp]
    convert hd using 1
    unfold J A
    norm_num [Nat.factorial]
    ring

end
end Sphere.Proofs.M623
