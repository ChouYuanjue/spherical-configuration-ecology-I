import SphereStatements
import SphereWork.M536.Tree
import Mathlib.Analysis.Calculus.Deriv.MeanValue

namespace Sphere.Proofs

open Sphere Sphere.Tasks Sphere.Work.M536

private lemma sigmaNorm_zero : SigmaNorm 0 = 0 := by
  unfold SigmaNorm
  simp only [mul_zero, neg_zero, Real.exp_zero]
  ring

private lemma alphaNorm_zero : AlphaNorm 0 = 0 := by
  unfold AlphaNorm
  simp only [mul_zero, neg_zero, Real.exp_zero]
  ring

private lemma sigmaNorm_neg_on_lo {s : ℝ} (hs : 0 < s) (hhi : s ≤ 1.4344626) : SigmaNorm s < 0 := by
  rcases le_or_gt s (1 / 100) with hs0 | hs1
  · have hcont : ContinuousOn SigmaNorm (Set.Icc 0 (1 / 100)) :=
      fun x _ => (hasDerivAt_SigmaNorm x).continuousAt.continuousWithinAt
    have hanti : StrictAntiOn SigmaNorm (Set.Icc 0 (1 / 100)) :=
      strictAntiOn_of_deriv_neg (convex_Icc _ _) hcont fun x hx =>
        (hasDerivAt_SigmaNorm x).deriv ▸ sigmaDeriv_neg_near0 (interior_subset hx).1 (interior_subset hx).2
    rw [← sigmaNorm_zero]
    exact hanti ⟨le_refl _, by norm_num⟩ ⟨hs.le, hs0⟩ hs
  · exact sigma_neg_mid hs1.le hhi

private lemma alphaNorm_neg_on_lo {s : ℝ} (hs : 0 < s) (hhi : s ≤ 2.4421840) : AlphaNorm s < 0 := by
  rcases le_or_gt s (1 / 100) with hs0 | hs1
  · have hcont : ContinuousOn AlphaNorm (Set.Icc 0 (1 / 100)) :=
      fun x _ => (hasDerivAt_AlphaNorm x).continuousAt.continuousWithinAt
    have hanti : StrictAntiOn AlphaNorm (Set.Icc 0 (1 / 100)) :=
      strictAntiOn_of_deriv_neg (convex_Icc _ _) hcont fun x hx =>
        (hasDerivAt_AlphaNorm x).deriv ▸ alphaDeriv_neg_near0 (interior_subset hx).1 (interior_subset hx).2
    rw [← alphaNorm_zero]
    exact hanti ⟨le_refl _, by norm_num⟩ ⟨hs.le, hs0⟩ hs
  · exact alpha_neg_mid hs1.le hhi

theorem verifiedM536 (_hM535 : M535) : M536 := by
  have hsig_eq : ∀ s : ℝ, 0 < s → eightSigma s = Real.exp (g0_0 * s) * SigmaNorm s := by
    intro s hs
    rw [eightSigma_eq s hs.ne', eightSigmaFormula_eq_mul_SigmaNorm]
  have hal_eq : ∀ s : ℝ, 0 < s → eightAlpha s = Real.exp (g0_0 * s) * AlphaNorm s := by
    intro s hs
    rw [eightAlpha_eq s hs.ne', eightAlphaFormula_eq_mul_AlphaNorm]
  -- Root t1 for eightSigma in (1.4344626, 1.4344628):
  have hs_cont : ContinuousOn SigmaNorm (Set.Icc 1.4344626 1.4344628) :=
    fun x _ => (hasDerivAt_SigmaNorm x).continuousAt.continuousWithinAt
  have hs_nl : SigmaNorm 1.4344626 < 0 := sigmaNorm_neg_on_lo (by norm_num) (le_refl _)
  have hs_pr : 0 < SigmaNorm 1.4344628 := sigma_pos_hi (le_refl _) (by norm_num)
  rcases intermediate_value_Icc (by norm_num : (1.4344626 : ℝ) ≤ 1.4344628) hs_cont ⟨hs_nl.le, hs_pr.le⟩ with ⟨t1, ht1Icc, ht1_z⟩
  have ht1_lo : (1.4344626 : ℝ) < t1 := by
    rcases lt_or_eq_of_le ht1Icc.1 with h | h; exact h; rw [← h] at ht1_z; linarith only [ht1_z, hs_nl]
  have ht1_hi : t1 < (1.4344628 : ℝ) := by
    rcases lt_or_eq_of_le ht1Icc.2 with h | h; exact h; rw [h] at ht1_z; linarith only [ht1_z, hs_pr]
  have ht1_pos : 0 < t1 := by linarith only [ht1_lo]
  have hs_mono : StrictMonoOn SigmaNorm (Set.Icc 1.4344626 1.4344628) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _) hs_cont fun x hx =>
      (hasDerivAt_SigmaNorm x).deriv ▸ sigmaDeriv_pos_win (interior_subset hx).1 (interior_subset hx).2
  have hs_neg : ∀ s : ℝ, 0 < s → s < t1 → SigmaNorm s < 0 := fun s hs hst => by
    rcases le_or_gt s 1.4344626 with hs1 | hs1
    · exact sigmaNorm_neg_on_lo hs hs1
    · rw [← ht1_z]; exact hs_mono ⟨hs1.le, (hst.trans ht1_hi).le⟩ ht1Icc hst
  have hs_pos : ∀ s : ℝ, t1 < s → 0 < SigmaNorm s := fun s hts => by
    rcases lt_or_ge s 1.4344628 with hs1 | hs1
    · rw [← ht1_z]; exact hs_mono ht1Icc ⟨(ht1_lo.trans hts).le, hs1.le⟩ hts
    · rcases le_or_gt s 8 with hs8 | hs8
      · exact sigma_pos_hi hs1 hs8
      · exact sigmaNorm_tail_pos hs8.le
  have hset1 : {s : ℝ | 0 < s ∧ eightSigma s = 0} = {t1} := by
    ext s; simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hs, hz⟩
      rw [hsig_eq s hs, mul_eq_zero] at hz
      rcases hz with hz | hz
      · exact absurd hz (Real.exp_pos _).ne'
      · rcases lt_trichotomy s t1 with hlt | heq | hgt
        · exact absurd hz (hs_neg s hs hlt).ne
        · exact heq
        · exact absurd hz (hs_pos s hgt).ne'
    · intro hs_eq; rw [hs_eq]; refine ⟨ht1_pos, ?_⟩; rw [hsig_eq t1 ht1_pos, ht1_z, mul_zero]
  have ht1_eq : eightT1 = t1 := by unfold eightT1; rw [hset1, csInf_singleton]
  have hds1 : 0 < deriv eightSigma eightT1 := by
    rw [ht1_eq]
    have hev : eightSigma =ᶠ[nhds t1] fun s => Real.exp (g0_0 * s) * SigmaNorm s :=
      Filter.eventually_of_mem (isOpen_Ioi.mem_nhds (show t1 ∈ Set.Ioi (0 : ℝ) from ht1_pos)) fun s (hs : 0 < s) => hsig_eq s hs
    have hd_exp : HasDerivAt (fun s => Real.exp (g0_0 * s)) (g0_0 * Real.exp (g0_0 * t1)) t1 := by
      simpa [mul_comm] using ((hasDerivAt_id t1).const_mul g0_0).exp
    have hd_prod := hd_exp.fun_mul (hasDerivAt_SigmaNorm t1)
    have hval : g0_0 * Real.exp (g0_0 * t1) * SigmaNorm t1 + Real.exp (g0_0 * t1) * SigmaNormDeriv t1 =
        Real.exp (g0_0 * t1) * SigmaNormDeriv t1 := by rw [ht1_z]; ring
    rw [hval] at hd_prod
    rw [(hd_prod.congr_of_eventuallyEq hev).deriv]
    exact mul_pos (Real.exp_pos _) (sigmaDeriv_pos_win ht1_lo.le ht1_hi.le)
  -- Root t2 for eightAlpha in (2.4421840, 2.4421842):
  have ha_cont : ContinuousOn AlphaNorm (Set.Icc 2.4421840 2.4421842) :=
    fun x _ => (hasDerivAt_AlphaNorm x).continuousAt.continuousWithinAt
  have ha_nl : AlphaNorm 2.4421840 < 0 := alphaNorm_neg_on_lo (by norm_num) (le_refl _)
  have ha_pr : 0 < AlphaNorm 2.4421842 := alpha_pos_hi (le_refl _) (by norm_num)
  rcases intermediate_value_Icc (by norm_num : (2.4421840 : ℝ) ≤ 2.4421842) ha_cont ⟨ha_nl.le, ha_pr.le⟩ with ⟨t2, ht2Icc, ht2_z⟩
  have ht2_lo : (2.4421840 : ℝ) < t2 := by
    rcases lt_or_eq_of_le ht2Icc.1 with h | h; exact h; rw [← h] at ht2_z; linarith only [ht2_z, ha_nl]
  have ht2_hi : t2 < (2.4421842 : ℝ) := by
    rcases lt_or_eq_of_le ht2Icc.2 with h | h; exact h; rw [h] at ht2_z; linarith only [ht2_z, ha_pr]
  have ht2_pos : 0 < t2 := by linarith only [ht2_lo]
  have ha_mono : StrictMonoOn AlphaNorm (Set.Icc 2.4421840 2.4421842) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _) ha_cont fun x hx =>
      (hasDerivAt_AlphaNorm x).deriv ▸ alphaDeriv_pos_win (interior_subset hx).1 (interior_subset hx).2
  have ha_neg : ∀ s : ℝ, 0 < s → s < t2 → AlphaNorm s < 0 := fun s hs hst => by
    rcases le_or_gt s 2.4421840 with hs1 | hs1
    · exact alphaNorm_neg_on_lo hs hs1
    · rw [← ht2_z]; exact ha_mono ⟨hs1.le, (hst.trans ht2_hi).le⟩ ht2Icc hst
  have ha_pos : ∀ s : ℝ, t2 < s → 0 < AlphaNorm s := fun s hts => by
    rcases lt_or_ge s 2.4421842 with hs1 | hs1
    · rw [← ht2_z]; exact ha_mono ht2Icc ⟨(ht2_lo.trans hts).le, hs1.le⟩ hts
    · rcases le_or_gt s 8 with hs8 | hs8
      · exact alpha_pos_hi hs1 hs8
      · exact alphaNorm_tail_pos hs8.le
  have hset2 : {s : ℝ | 0 < s ∧ eightAlpha s = 0} = {t2} := by
    ext s; simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hs, hz⟩
      rw [hal_eq s hs, mul_eq_zero] at hz
      rcases hz with hz | hz
      · exact absurd hz (Real.exp_pos _).ne'
      · rcases lt_trichotomy s t2 with hlt | heq | hgt
        · exact absurd hz (ha_neg s hs hlt).ne
        · exact heq
        · exact absurd hz (ha_pos s hgt).ne'
    · intro hs_eq; rw [hs_eq]; refine ⟨ht2_pos, ?_⟩; rw [hal_eq t2 ht2_pos, ht2_z, mul_zero]
  have ht2_eq : eightT2 = t2 := by unfold eightT2; rw [hset2, csInf_singleton]
  have hds2 : 0 < deriv eightAlpha eightT2 := by
    rw [ht2_eq]
    have hev : eightAlpha =ᶠ[nhds t2] fun s => Real.exp (g0_0 * s) * AlphaNorm s :=
      Filter.eventually_of_mem (isOpen_Ioi.mem_nhds (show t2 ∈ Set.Ioi (0 : ℝ) from ht2_pos)) fun s (hs : 0 < s) => hal_eq s hs
    have hd_exp : HasDerivAt (fun s => Real.exp (g0_0 * s)) (g0_0 * Real.exp (g0_0 * t2)) t2 := by
      simpa [mul_comm] using ((hasDerivAt_id t2).const_mul g0_0).exp
    have hd_prod := hd_exp.fun_mul (hasDerivAt_AlphaNorm t2)
    have hval : g0_0 * Real.exp (g0_0 * t2) * AlphaNorm t2 + Real.exp (g0_0 * t2) * AlphaNormDeriv t2 =
        Real.exp (g0_0 * t2) * AlphaNormDeriv t2 := by rw [ht2_z]; ring
    rw [hval] at hd_prod
    rw [(hd_prod.congr_of_eventuallyEq hev).deriv]
    exact mul_pos (Real.exp_pos _) (alphaDeriv_pos_win ht2_lo.le ht2_hi.le)
  refine ⟨ht1_eq ▸ ht1_lo, ht1_eq ▸ ht1_hi, ht2_eq ▸ ht2_lo, ht2_eq ▸ ht2_hi, hds1, hds2, ?_⟩
  intro s hs
  rw [ht1_eq, ht2_eq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · constructor
    · intro hneg
      rw [hsig_eq s hs] at hneg
      have hneg' : SigmaNorm s < 0 := by nlinarith only [hneg, Real.exp_pos (g0_0 * s)]
      by_contra hge
      rcases eq_or_lt_of_le (not_lt.mp hge) with rfl | hgt
      · linarith only [hneg', ht1_z]
      · linarith only [hneg', hs_pos s hgt]
    · intro hst; rw [hsig_eq s hs]; exact mul_neg_of_pos_of_neg (Real.exp_pos _) (hs_neg s hs hst)
  · constructor
    · intro hz
      rw [hsig_eq s hs, mul_eq_zero] at hz
      rcases hz with hz | hz
      · exact absurd hz (Real.exp_pos _).ne'
      · rcases lt_trichotomy s t1 with hlt | heq | hgt
        · exact absurd hz (hs_neg s hs hlt).ne
        · exact heq
        · exact absurd hz (hs_pos s hgt).ne'
    · intro hs_eq; rw [hs_eq, hsig_eq t1 ht1_pos, ht1_z, mul_zero]
  · constructor
    · intro hneg
      rw [hal_eq s hs] at hneg
      have hneg' : AlphaNorm s < 0 := by nlinarith only [hneg, Real.exp_pos (g0_0 * s)]
      by_contra hge
      rcases eq_or_lt_of_le (not_lt.mp hge) with rfl | hgt
      · linarith only [hneg', ht2_z]
      · linarith only [hneg', ha_pos s hgt]
    · intro hst; rw [hal_eq s hs]; exact mul_neg_of_pos_of_neg (Real.exp_pos _) (ha_neg s hs hst)
  · constructor
    · intro hz
      rw [hal_eq s hs, mul_eq_zero] at hz
      rcases hz with hz | hz
      · exact absurd hz (Real.exp_pos _).ne'
      · rcases lt_trichotomy s t2 with hlt | heq | hgt
        · exact absurd hz (ha_neg s hs hlt).ne
        · exact heq
        · exact absurd hz (ha_pos s hgt).ne'
    · intro hs_eq; rw [hs_eq, hal_eq t2 ht2_pos, ht2_z, mul_zero]

end Sphere.Proofs
