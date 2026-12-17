import SphereWork.M814.Gap
import SphereWork.M814.Energy
import SphereWork.M814.Symmetry
import SphereWork.M814.Smooth
import Mathlib.Analysis.Convex.Deriv

noncomputable section
open Filter Set
open scoped Topology
namespace Sphere.Work.M814
open Sphere Sphere.Tasks

private lemma second_nonneg {g : ℝ → ℝ} (hs : ContDiffAt ℝ 2 g 0)
    (hmin : ∀ᶠ v in 𝓝 (0:ℝ), g 0 ≤ g v) : 0 ≤ iteratedDeriv 2 g 0 := by
  by_contra! hneg
  have d₁ : ContDiffAt ℝ 1 (deriv g) 0 := hs.derivWithin (by norm_num)
  have d₂ : ContDiffAt ℝ 0 (deriv (deriv g)) 0 := d₁.derivWithin (by norm_num)
  have hc : ContinuousAt (iteratedDeriv 2 g) 0 := by
    rw [iteratedDeriv_eq_iterate]
    exact d₂.continuousAt
  have hder : ∀ᶠ v in 𝓝 (0:ℝ), iteratedDeriv 2 g v < 0 := hc.tendsto (Iio_mem_nhds hneg)
  have hall : ∀ᶠ v in 𝓝 (0:ℝ), g 0 ≤ g v ∧ ContinuousAt g v ∧ iteratedDeriv 2 g v < 0 := by
    filter_upwards [hmin, hs.eventually (by norm_num), hder] with v hm hd hh
    exact ⟨hm,hd.continuousAt,hh⟩
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp hall
  have hconc : StrictConcaveOn ℝ (Metric.ball (0:ℝ) δ) g := by
    apply strictConcaveOn_of_deriv2_neg (convex_ball 0 δ)
    · exact fun t ht => (hball ht).2.1.continuousWithinAt
    · intro t ht
      rw [← iteratedDeriv_eq_iterate]
      exact (hball (interior_subset ht)).2.2
  have hl : -δ/2 ∈ Metric.ball (0:ℝ) δ := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonpos (by linarith)]; linarith
  have hr : δ/2 ∈ Metric.ball (0:ℝ) δ := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg (by linarith)]; linarith
  have hh : (1/2 : ℝ) • g (-δ/2) + (1/2 : ℝ) • g (δ/2) <
      g ((1/2 : ℝ) • (-δ/2)+(1/2 : ℝ) • (δ/2)) :=
    hconc.2 hl hr (by linarith) (by norm_num) (by norm_num) (by norm_num)
  simp only [smul_eq_mul] at hh
  rw [show (1/2:ℝ)*(-δ/2)+(1/2)*(δ/2)=0 by ring] at hh
  linarith [(hball hl).1,(hball hr).1]

lemma arc_curvature (h811 : M811) (h812 : M812) (h813 : M813) (h403 : M403)
    (h122 : M122) (f : ℝ → ℝ) (hf : ContDiff ℝ 3 f)
    (hp : ∀ t ∈ Set.Icc (-1:ℝ) 1, 0 < iteratedDeriv 3 f t) :
    0 < iteratedDeriv 2 (fun v => Energy (dot f) (designArc v)) 0 := by
  obtain ⟨z,hz,hmin⟩ := isCompact_Icc.exists_isMinOn (s:=Set.Icc (-1:ℝ) 1)
    (f:=iteratedDeriv 3 f) ⟨0,by norm_num⟩ (hf.continuous_iteratedDeriv' 3).continuousOn
  let c := iteratedDeriv 3 f z
  let a := c/6*cubicRate
  let E' := fun v => Energy (dot f) (designArc v)
  let g := fun v : ℝ => E' v - a*v^2
  have hc : 0 < c := hp z hz
  have ha : 0 < a := mul_pos (by positivity) cubicRate_pos
  have hbound {v : ℝ} (hv : arcRange v) : a*v^2 ≤ E' v - E' 0 := by
    calc a*v^2 = c/6*(cubicRate*v^2) := by dsimp [a]; ring
         _ ≤ c/6*(moment (designArc v) 3 - moment (designArc 0) 3) :=
           mul_le_mul_of_nonneg_left (cubic_gap_bound h811 hv) (by positivity)
         _ ≤ _ := arc_energy_bound h811 h812 h813 h403 h122 f hf c v (fun t ht => hmin ht) hv
  have hs := arc_energy_smooth_at_zero h811 f hf
  have hquad : ContDiff ℝ 2 (fun v : ℝ => v^2) := by fun_prop
  have hreg : ContDiffAt ℝ 2 g 0 := hs.sub ((contDiff_const.mul hquad).contDiffAt)
  have hw : 0 < 1/Real.sqrt 3 := by positivity
  have hm : ∀ᶠ v in 𝓝 (0:ℝ), g 0 ≤ g v := by
    filter_upwards [Ioo_mem_nhds (show -(1/Real.sqrt 3)<(0:ℝ) by linarith) hw] with v hv
    have h := hbound (v:=|v|) ⟨abs_nonneg v, (abs_lt.mpr ⟨hv.1,hv.2⟩).le⟩
    have he : E' |v| = E' v := by
      by_cases hv' : 0 ≤ v
      · rw [abs_of_nonneg hv']
      · rw [abs_of_neg (lt_of_not_ge hv')]
        exact arc_energy_even f v
    rw [he,sq_abs] at h
    dsimp only [g]
    nlinarith
  have H := second_nonneg hreg hm
  change 0 ≤ iteratedDeriv 2 (fun v : ℝ => E' v - a*v^2) 0 at H
  rw [iteratedDeriv_fun_sub hs ((contDiff_const.mul hquad).contDiffAt),
      iteratedDeriv_const_mul a hquad.contDiffAt, iteratedDeriv_pow] at H
  norm_num [Nat.descFactorial] at H
  change 0 < iteratedDeriv 2 E' 0
  linarith

end Sphere.Work.M814
