import SphereWork.M623.PhaseExtraction

/-!
# Mixed derivative from the twelfth jet

The first derivative of the invariant curve vanishes at the origin.
Its acceleration is entirely in the first coordinate.
-/

namespace Sphere.Proofs.M623
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section


private theorem mixed_eq {P : Plane → ℝ} (hp : AnalyticAt ℝ P 0) :
    mixedPent P = dd (1,0) (dd (0,1) P) 0 := by
  let J := dd (0,1) P
  have hd : ContDiffAt ℝ 1 P 0 := hp.contDiffAt
  have ht : Tendsto (fun t : ℝ => (t,(0:ℝ))) (𝓝 0) (𝓝 0) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  have he : (fun s => deriv (fun v => P (s,v)) 0) =ᶠ[𝓝 0] fun s => J (s,0) := by
    filter_upwards [ht.eventually (hd.eventually (by simp))] with s hs
    exact vertical_deriv (hs.differentiableAt one_ne_zero)
  have hJ : ContDiffAt ℝ ∞ J 0 := dd_smooth _ (hp.contDiffAt (n := ∞)) (by simp)
  have hu : HasDerivAt (fun s : ℝ => (s,(0:ℝ))) (1,0) 0 :=
    (hasDerivAt_id' 0).prodMk (hasDerivAt_const 0 (0:ℝ))
  unfold mixedPent
  rw [he.deriv_eq]
  exact (dd_curve (1,0) (g := fun t : ℝ => (t,(0:ℝ)))
    (hJ.differentiableAt (by simp)) hu).deriv

private theorem acceleration (h a : ℝ) {J : Plane → ℝ} (hJ : ContDiffAt ℝ ∞ J 0) :
    radial 2 (probe J h) a = 2*h^2*dd (1,0) J 0 := by
  let p (r : ℝ) : Plane := ((h*r)^2,a*(h*r)^10)
  let v (r : ℝ) : Plane := (2*h^2*r,10*a*h^10*r^9)
  have p0 : p 0 = 0 := by simp [p]
  have v0 : v 0 = 0 := by simp [v]
  have hp (r : ℝ) : HasDerivAt p (v r) r := by
    have hd := (hasDerivAt_id' r).const_mul h
    convert (hd.pow 2).prodMk ((hd.pow 10).const_mul a) using 1
    ext <;> simp [v] <;> ring
  have hv : HasDerivAt v ((2*h^2) • ((1,0):Plane)) 0 := by
    convert ((hasDerivAt_id' (0:ℝ)).const_mul (2*h^2)).prodMk
      (((hasDerivAt_id' (0:ℝ)).pow 9).const_mul (10*a*h^10)) using 1
    simp
  have hj : ContDiffAt ℝ 1 J (p 0) := by rw [p0]; exact hJ.of_le (by simp)
  have he : deriv (J ∘ p) =ᶠ[𝓝 0] fun r => fderiv ℝ J (p r) (v r) := by
    filter_upwards [(hp 0).continuousAt.eventually (hj.eventually (by simp))] with r hr
    exact ((hr.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt r (hp r)).deriv
  have hd : ContDiffAt ℝ 1 (fderiv ℝ J) (p 0) := by
    rw [p0]
    exact hJ.fderiv_right (by simp)
  have hc := (hd.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt 0 (hp 0)
  have hval := hc.clm_apply hv
  change iteratedDeriv 2 (J ∘ p) 0 = _
  rw [iteratedDeriv_succ' (n := 1),iteratedDeriv_one,he.deriv_eq]
  rw [v0,map_zero,zero_add,Function.comp_apply,p0,map_smul,smul_eq_mul] at hval
  exact hval.deriv

theorem mixed_extraction {P : Plane → ℝ} (hp : AnalyticAt ℝ P 0) (h : ℝ) :
    radial 12 (probe P h) 1 - radial 12 (probe P h) (-1) =
      2 * (12:ℕ).factorial * h^12 * mixedPent P := by
  let K := (12:ℕ).factorial * h^12 * mixedPent P
  have hd (a : ℝ) : HasDerivAt (radial 12 (probe P h)) K a := by
    have hJ := dd_smooth ((0,1):Plane) (hp.contDiffAt (n := ∞)) (m := ∞) (by simp)
    have hs := probe_slope hp.contDiffAt h a 2
    rw [acceleration h a hJ,← mixed_eq hp] at hs
    convert hs using 1
    unfold K
    norm_num [Nat.factorial]
    ring
  let f := fun a => radial 12 (probe P h) a - a*K
  have hf (a : ℝ) : HasDerivAt f 0 a := by
    have hg := (hd a).sub ((hasDerivAt_id' a).mul_const K)
    rw [one_mul,sub_self] at hg
    exact hg
  have he := is_const_of_deriv_eq_zero (fun a => (hf a).differentiableAt)
    (fun a => (hf a).deriv) 1 (-1)
  unfold f K at he
  linarith

end
end Sphere.Proofs.M623
