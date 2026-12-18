import SphereWork.M625.Recovery
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! # The invariant differential and comparison of second derivatives -/

namespace Sphere.Proofs.M625
open Sphere.Tasks Filter Set
open scoped RealInnerProductSpace Topology ContDiff
noncomputable section


open Real

theorem invariant_regular (hi : M611) {r : ℝ} (hr : 0 < r) :
    Function.Injective (fderiv ℝ pentInvariant (r • axis)) := by
  let F := fderiv ℝ pentInvariant (r • axis)
  let v : Plane := (-r*sin φ,r*cos φ)
  have hd := (invariant_analytic (r • axis)).differentiableAt.hasFDerivAt
  have h₁ : F axis = (2*r,0) := by
    have h : HasDerivAt (fun t : ℝ => t • axis) axis r := by
      simpa using (hasDerivAt_id' r).smul_const axis
    have ht := hd.comp_hasDerivAt r (f := fun t : ℝ => t • axis) h
    rw [show pentInvariant ∘ (fun t : ℝ => t • axis) = fun t => (t^2,0) from
      funext (zero_phase hi)] at ht
    exact (ht.unique (((hasDerivAt_id' r).pow 2).prodMk (hasDerivAt_const _ (0:ℝ)))).trans
      (by norm_num)
  have h₂ : F v = (0,-10*r^10) := by
    let p := fun t => (r*cos t,r*sin t)
    have h : HasDerivAt p v φ := by
      convert ((hasDerivAt_cos φ).const_mul r).prodMk ((hasDerivAt_sin φ).const_mul r) using 1
      simp [v]
    have ht := hd.comp_hasDerivAt φ (f := p) h
    rw [show pentInvariant ∘ p = fun t => (r^2,r^10*cos (10*t)) from
      funext (hi.2.1 r)] at ht
    have hs := (hasDerivAt_const φ (r^2)).prodMk
      ((((hasDerivAt_id' φ).const_mul 10).cos).const_mul (r^10))
    refine (ht.unique hs).trans ?_
    rw [show 10*φ = π/2 by unfold φ; ring,sin_pi_div_two]
    congr 1
    ring
  have hsurj : Function.Surjective F.toLinearMap := by
    intro y
    refine ⟨(y.1/(2*r)) • axis + (y.2/(-10*r^10)) • v,?_⟩
    change F (_ + _) = _
    rw [map_add,map_smul,map_smul,h₁,h₂]
    apply Prod.ext <;> simp <;> field_simp
  exact LinearMap.injective_iff_surjective.mpr hsurj

private theorem second_nonneg {g : ℝ → ℝ} (ha : AnalyticAt ℝ g 0)
    (hm : IsLocalMin g 0) : 0 ≤ deriv (deriv g) 0 := by
  by_contra! hn
  have ht := ha.deriv.deriv.continuousAt.eventually (gt_mem_nhds hn)
  have hu : ∀ᶠ x in 𝓝 (0:ℝ), g 0 ≤ g x := hm
  obtain ⟨δ,hδ,hb⟩ := Metric.eventually_nhds_iff.mp
    (ha.eventually_analyticAt.and (ht.and hu))
  let r := δ/2
  have hr : 0 < r := by unfold r; positivity
  have hg (x : ℝ) (hx : x ∈ Icc 0 r) := hb (y := x)
    (by rw [dist_zero_right,Real.norm_eq_abs,abs_of_nonneg hx.1]
        exact hx.2.trans_lt (half_lt_self hδ))
  obtain ⟨x,hx,he⟩ := exists_deriv_eq_slope g hr
    (fun x hx => (hg x hx).1.continuousAt.continuousWithinAt)
    (fun x hx => (hg x (Ioo_subset_Icc_self hx)).1.differentiableAt.differentiableWithinAt)
  rw [sub_zero] at he
  have hp : 0 ≤ deriv g x := by
    rw [he]
    exact div_nonneg (sub_nonneg.mpr (hg r ⟨hr.le,le_rfl⟩).2.2) hr.le
  have hs : Icc 0 x ⊆ Icc 0 r := Icc_subset_Icc_right hx.2.le
  obtain ⟨y,hy,hv⟩ := exists_deriv_eq_slope (deriv g) hx.1
    (fun t ht => (hg t (hs ht)).1.deriv.continuousAt.continuousWithinAt)
    (fun t ht => (hg t (hs (Ioo_subset_Icc_self ht))).1.deriv.differentiableAt.differentiableWithinAt)
  rw [hm.deriv_eq_zero,sub_zero,sub_zero] at hv
  exact (hg y (hs (Ioo_subset_Icc_self hy))).2.1.not_ge (hv.symm ▸ div_nonneg hp hx.1.le)

theorem second_comparison {f g : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0)
    (he : f 0 = g 0) (hl : ∀ᶠ t in 𝓝 0, g t ≤ f t) :
    deriv (deriv g) 0 ≤ deriv (deriv f) 0 := by
  have hm : IsLocalMin (f-g) 0 := by
    filter_upwards [hl] with t ht
    simp only [Pi.sub_apply,he,sub_self]
    exact sub_nonneg.mpr ht
  have h := second_nonneg (hf.sub hg) hm
  have hd : deriv (f-g) =ᶠ[𝓝 0] (deriv f - deriv g) := by
    filter_upwards [hf.eventually_analyticAt,hg.eventually_analyticAt] with t ht hu
    exact (ht.differentiableAt.hasDerivAt.sub hu.differentiableAt.hasDerivAt).deriv
  rw [hd.deriv_eq,(hf.deriv.differentiableAt.hasDerivAt.sub
    hg.deriv.differentiableAt.hasDerivAt).deriv] at h
  exact sub_nonneg.mp h

end
end Sphere.Proofs.M625
