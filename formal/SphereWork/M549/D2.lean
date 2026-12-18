/- Adapted from SphereWork/M537/D2.lean by @Fenyutanchan,
   Phat-137/spherical-configuration-ecology-I #826, CC BY-NC 4.0.
   Source tree 49a0b18657115d659975d253bac5a0cf8c05683c.
   M549 uses local names and imports. -/
import SphereWork.M549.Energy4

/-!
# M537：沿直线的二阶导数与严格凹性

对开集上二阶连续可微的 `G`，沿直线 `t ↦ p + t•w` 的一、二阶导数分别是
`DG(p + t•w) w` 与 `D²G(p + t•w) w w`，后者关于基点连续。
若沿直线的函数为偶函数且二阶导数在 `[0, r]` 上为负，则它在 `[0, r]` 上严格递减。
本文件取自@Fenyutanchan 在 PR #821（M539）中的同名文件（只保留一般赋范空间中的引理）。
-/

noncomputable section
open Filter Topology

namespace Sphere.Proofs.M549Work
open Sphere Sphere.Tasks

section D2
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {G : V → ℝ} {U : Set V}

theorem line_deriv (p w : V) (t : ℝ) : HasDerivAt (fun t : ℝ => p + t • w) w t := by
  simpa using ((hasDerivAt_id t).smul_const w).const_add p

theorem line_hasDerivAt (hG : ContDiffOn ℝ 2 G U) (hU : IsOpen U) {p w : V} {t : ℝ}
    (ht : p + t • w ∈ U) :
    HasDerivAt (fun t : ℝ => G (p + t • w)) (fderiv ℝ G (p + t • w) w) t := by
  have hd : DifferentiableAt ℝ G (p + t • w) :=
    (hG.contDiffAt (hU.mem_nhds ht)).differentiableAt (by norm_num)
  exact hd.hasFDerivAt.comp_hasDerivAt t (line_deriv p w t)

theorem line_hasDerivAt2 (hG : ContDiffOn ℝ 2 G U) (hU : IsOpen U) {p w : V} {t : ℝ}
    (ht : p + t • w ∈ U) :
    HasDerivAt (fun t : ℝ => fderiv ℝ G (p + t • w) w)
      (fderiv ℝ (fderiv ℝ G) (p + t • w) w w) t := by
  have h1 : ContDiffOn ℝ 1 (fderiv ℝ G) U := hG.fderiv_of_isOpen hU (by norm_num)
  have hd : DifferentiableAt ℝ (fderiv ℝ G) (p + t • w) :=
    (h1.contDiffAt (hU.mem_nhds ht)).differentiableAt (by norm_num)
  have h2 := hd.hasFDerivAt.comp_hasDerivAt t (line_deriv p w t)
  have h3 := h2.clm_apply (hasDerivAt_const t w)
  refine h3.congr_deriv ?_
  simp

theorem iter2_line (hG : ContDiffOn ℝ 2 G U) (hU : IsOpen U) {p w : V} (hp : p ∈ U) :
    iteratedDeriv 2 (fun t : ℝ => G (p + t • w)) 0 = fderiv ℝ (fderiv ℝ G) p w w := by
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), p + t • w ∈ U := by
    have hc : Continuous (fun t : ℝ => p + t • w) := by fun_prop
    exact hc.continuousAt.preimage_mem_nhds (by simpa using hU.mem_nhds hp)
  have hderiv : deriv (fun t : ℝ => G (p + t • w)) =ᶠ[𝓝 0]
      fun t : ℝ => fderiv ℝ G (p + t • w) w :=
    hev.mono fun t ht => (line_hasDerivAt hG hU ht).deriv
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hderiv.deriv_eq]
  have := (line_hasDerivAt2 hG hU (p := p) (w := w) (t := 0) (by simpa using hp)).deriv
  simpa using this

theorem cont_D2 (hG : ContDiffOn ℝ 2 G U) (hU : IsOpen U) (w : V) :
    ContinuousOn (fun p => fderiv ℝ (fderiv ℝ G) p w w) U := by
  have h1 : ContDiffOn ℝ 1 (fderiv ℝ G) U := hG.fderiv_of_isOpen hU (by norm_num)
  have h2 : ContinuousOn (fderiv ℝ (fderiv ℝ G)) U :=
    h1.continuousOn_fderiv_of_isOpen hU le_rfl
  exact (h2.clm_apply continuousOn_const).clm_apply continuousOn_const

/-- 偶函数且二阶导数为负：在 `[0, r]` 上严格递减。 -/
theorem strictAnti_of_D2 (hG : ContDiffOn ℝ 2 G U) (hU : IsOpen U) {p0 w : V} {r : ℝ}
    (hr : 0 < r) (hseg : ∀ t ∈ Set.Icc (-r) r, p0 + t • w ∈ U)
    (hneg : ∀ t ∈ Set.Icc 0 r, fderiv ℝ (fderiv ℝ G) (p0 + t • w) w w < 0)
    (heven : ∀ t : ℝ, G (p0 + (-t) • w) = G (p0 + t • w)) :
    StrictAntiOn (fun t : ℝ => G (p0 + t • w)) (Set.Icc 0 r) := by
  have hseg' : ∀ t ∈ Set.Icc 0 r, p0 + t • w ∈ U := fun t ht =>
    hseg t ⟨by linarith [ht.1], ht.2⟩
  have h0 : p0 + (0 : ℝ) • w ∈ U := hseg' 0 ⟨le_rfl, hr.le⟩
  -- 一阶导数在零点为零
  have hD0 : fderiv ℝ G (p0 + (0 : ℝ) • w) w = 0 := by
    have h1 := line_hasDerivAt hG hU h0
    have h1' : HasDerivAt (fun t : ℝ => G (p0 + t • w)) (fderiv ℝ G (p0 + (0 : ℝ) • w) w)
        (-0 : ℝ) := by
      rw [neg_zero]; exact h1
    have h2 := h1'.comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
    have heq : ((fun t : ℝ => G (p0 + t • w)) ∘ Neg.neg) = fun t : ℝ => G (p0 + t • w) := by
      funext t; simp only [Function.comp]; exact heven t
    rw [heq] at h2
    have := h1.unique h2
    linarith
  -- 一阶导数严格递减
  have hD1 : StrictAntiOn (fun t : ℝ => fderiv ℝ G (p0 + t • w) w) (Set.Icc 0 r) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc 0 r)
    · intro t ht
      exact (line_hasDerivAt2 hG hU (hseg' t ht)).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(line_hasDerivAt2 hG hU (hseg' t (Set.Ioo_subset_Icc_self ht))).deriv]
      exact hneg t (Set.Ioo_subset_Icc_self ht)
  apply strictAntiOn_of_deriv_neg (convex_Icc 0 r)
  · intro t ht
    exact (line_hasDerivAt hG hU (hseg' t ht)).continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    rw [(line_hasDerivAt hG hU (hseg' t (Set.Ioo_subset_Icc_self ht))).deriv]
    have := hD1 ⟨le_rfl, hr.le⟩ (Set.Ioo_subset_Icc_self ht) ht.1
    simp only at this
    linarith

end D2

end Sphere.Proofs.M549Work
